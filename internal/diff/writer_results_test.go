package diff

import (
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
)

// resultWriter can return a short count with no error. That violates
// io.Writer's error rule but respects the count rule of docs/trust.md.
// The copy loop supplies ErrShortWrite where Fprintf passes nil through.
type resultWriter struct {
	n   int
	err error
}

func (w resultWriter) Write([]byte) (int, error) { return w.n, w.err }

// TestWriterResults supplies Go observations as hypotheses about the
// opaque inputs. Lean must prove the count, error and next tick given
// those observations, without relying on compiled placeholder values.
func TestWriterResults(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	errors := map[error]string{nil: "none", io.ErrClosedPipe: "Io.errClosedPipe", io.ErrShortWrite: "Io.errShortWrite"}
	var proof strings.Builder
	proof.WriteString(`import Go2Lean.WriterResults
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

example (w : Writer) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ writerWriteResult w p
    ⦃ fun (n, _) _ => n.toInt ≤ p.size; fun _ => True ⦄ := by
  vcgen
  all_goals omega

example (w : Writer) (e : GoError) (h : writerStop 9 w = some e) :
    (writerWriteResult w default).run { tick := 9 } = .error e := by
  rw [writerWriteResult_run, writeAt, h]
  rfl

example (w : Writer) (r : Reader) (h : copyOutcome 4 w r = .ok (Int64.minValue, none)) :
    (ioCopyResult w r).run { tick := 4 } = .ok ((Int64.minValue, none), { tick := 5 }) := by
  rw [ioCopyResult_run, h]
  rfl

example (w : Writer) (s : GoString) (e : Err)
    (h : writeStringOutcome 7 w s = .ok (0, some e)) :
    (writerWriteStringResult w s).run { tick := 7 } = .ok ((0, some e), { tick := 8 }) := by
  rw [writerWriteStringResult_run, h]
  rfl

example (w : Writer) (p : Slice UInt8) (e : Err)
    (h0 : writerStop 0 w = none) (h1 : writerStop 1 w = none)
    (he0 : writerError 0 w = none) (he1 : writerError 1 w = some e) :
    (do
      let a ← writerWriteResult w p
      let b ← writerWriteResult w p
      pure (a.2, b.2) : GoIO _).run {} = .ok ((none, some e), { tick := 2 }) := by
  change Except.bind ((writerWriteResult w p).run {tick := 0}) (fun a =>
    Except.bind ((writerWriteResult w p).run a.2) (fun b =>
      .ok ((a.1.2, b.1.2), b.2))) = _
  rw [writerWriteResult_run, writeAt, h0]
  change Except.bind ((writerWriteResult w p).run {tick := 1}) (fun b =>
    .ok ((writerError 0 w, b.1.2), b.2)) = _
  rw [writerWriteResult_run, writeAt, h1]
  change Except.ok ((writerError 0 w, writerError 1 w), ({tick := 2} : World)) = _
  rw [he0, he1]
`)
	for _, w := range []resultWriter{{3, nil}, {1, io.ErrClosedPipe}, {0, io.ErrClosedPipe}, {3, io.ErrClosedPipe}, {1, nil}} {
		n, e := w.Write([]byte("abc"))
		fn, fe := fmt.Fprintf(w, "abc")
		// Hide strings.Reader.WriteTo to exercise io.Copy's fallback loop.
		cn, ce := io.Copy(w, struct{ io.Reader }{strings.NewReader("abc")})
		fmt.Fprintf(&proof, `
example (w : Writer) (hs : writerStop 12 w = none)
    (hc : writerCount 12 w 3 = %d) (he : writerError 12 w = %s)
    (hf : (formattedBytes 12 (GoString.ofString "abc") []).size = 3) :
    (writerWriteResult w (Slice.ofList [97,98,99])).run { tick := 12 } =
      .ok ((%d,%s), { tick := 13 }) ∧
    (fmtFprintfResult w (GoString.ofString "abc") []).run { tick := 12 } =
      .ok ((%d,%s), { tick := 13 }) := by
  rw [writerWriteResult_run, fmtFprintfResult_run, hf]
  change finishOutput 12 (writeAt 12 w 3) = _ ∧ _
  rw [writeAt, hs]
  simp only [hc, he]
  exact ⟨rfl, rfl⟩

example (w : Writer) (r : Reader) (h : copyOutcome 5 w r = .ok (%d,%s)) :
    (ioCopyResult w r).run { tick := 5 } = .ok ((%d,%s), { tick := 6 }) := by
  rw [ioCopyResult_run, h]
  rfl
`, w.n, errors[w.err], n, errors[e], fn, errors[fe], cn, errors[ce], cn, errors[ce])
	}
	if out, err := runLeanFile(lean, proof.String(), false); err != nil {
		t.Fatalf("writer results: %v\n%s", err, out)
	}
}

// observedPrintWriter records the actual formatting length before choosing
// the opaque writer response. A short write with nil tests that neither
// printing function synthesizes io.ErrShortWrite.
type observedPrintWriter struct {
	limit       int
	err         error
	calls, size int
}

func (w *observedPrintWriter) Write(p []byte) (int, error) {
	w.calls++
	w.size = len(p)
	return min(w.limit, len(p)), w.err
}

func TestUnformattedWriterResults(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var proof strings.Builder
	proof.WriteString(`import Go2Lean.WriterResults
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

example (w : Writer) :
    ⦃ fun _ => True ⦄ fmtFprintResult w []
    ⦃ fun (n, _) _ => n.toInt = 0; fun _ => True ⦄ := by
  vcgen
  simp_all

example (w : Writer) :
    ⦃ fun _ => True ⦄ fmtFprintlnResult w []
    ⦃ fun (n, _) _ => 0 ≤ n.toInt ∧ n.toInt ≤ 1; fun _ => True ⦄ := by
  vcgen
  all_goals simp_all

example (w : Writer) (args : List FmtArg) (k : Nat) (e : GoError)
    (h : writerStop k w = some e) :
    (fmtFprintResult w args).run { tick := k } = .error e ∧
    (fmtFprintlnResult w args).run { tick := k } = .error e := by
  rw [fmtFprintResult_run, fmtFprintlnResult_run, writeAt, writeAt, h]
  exact ⟨rfl, rfl⟩

-- Even a zero-byte Fprint must reach Write and advance the tick. The
-- next call can stop the program independently of the first result.
example (w : Writer) (e : GoError) (hs : writerStop 0 w = none)
    (he : writerStop 1 w = some e) :
    (do
      let _ ← fmtFprintResult w []
      fmtFprintlnResult w [] : GoIO _).run {} = .error e := by
  change Except.bind ((fmtFprintResult w []).run {tick := 0})
    (fun a => (fmtFprintlnResult w []).run a.2) = _
  rw [fmtFprintResult_run, writeAt, hs]
  change (fmtFprintlnResult w []).run {tick := 1} = _
  rw [fmtFprintlnResult_run, writeAt, he]
  rfl
`)
	errors := map[error]string{nil: "none", io.ErrClosedPipe: "Io.errClosedPipe"}
	for _, op := range []struct {
		name    string
		newline bool
		call    func(io.Writer, ...any) (int, error)
	}{{"fmtFprintResult", false, fmt.Fprint}, {"fmtFprintlnResult", true, fmt.Fprintln}} {
		for _, args := range []struct {
			goArgs   []any
			leanArgs string
		}{
			{nil, "[]"},
			{[]any{"é", 1, 2}, `[.str "string" (GoString.ofString "é"), .int "int" 1, .int "int" 2]`},
		} {
			for _, response := range []resultWriter{{0, io.ErrClosedPipe}, {1, nil}, {1, io.ErrClosedPipe}, {99, nil}, {99, io.ErrClosedPipe}} {
				w := &observedPrintWriter{limit: response.n, err: response.err}
				n, e := op.call(w, args.goArgs...)
				if w.calls != 1 {
					t.Fatalf("%s made %d writes", op.name, w.calls)
				}
				// Only nonempty argument lists require a formatting hypothesis.
				var hypothesis, rewrite string
				if len(args.goArgs) != 0 {
					hypothesis = fmt.Sprintf("(hf : (printedBytes 8 %t %s).size = %d)", op.newline, args.leanArgs, w.size)
					rewrite = ", hf"
				}
				fmt.Fprintf(&proof, `
example (w : Writer) (hs : writerStop 8 w = none)
    (hc : writerCount 8 w %d = %d) (he : writerError 8 w = %s) %s :
    (%s w %s).run { tick := 8 } = .ok ((%d, %s), { tick := 9 }) := by
  rw [%s_run%s]
  change finishOutput 8 (writeAt 8 w %d) = _
  rw [writeAt, hs]
  simp only [hc, he]
  rfl
`, w.size, min(w.limit, w.size), errors[w.err], hypothesis, op.name, args.leanArgs, n, errors[e], op.name, rewrite, w.size)
			}
		}
	}
	if out, err := runLeanFile(lean, proof.String(), false); err != nil {
		t.Fatalf("print results: %v\n%s", err, out)
	}
}
