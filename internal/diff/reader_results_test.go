package diff

import (
	"io"
	"path/filepath"
	"testing"
)

type panicReader struct{ calls int }

func (r *panicReader) Read([]byte) (int, error) {
	r.calls++
	panic("read")
}

// A discarded result still invokes Read. Only ReadFull with an empty
// destination returns without consulting the reader (#593).
func TestReaderPanics(t *testing.T) {
	for _, tc := range []struct {
		name string
		call func(io.Reader)
	}{
		{"Read", func(r io.Reader) { r.Read(make([]byte, 1)) }},
		{"ReadEmpty", func(r io.Reader) { r.Read(nil) }},
		{"ReadFull", func(r io.Reader) { io.ReadFull(r, make([]byte, 1)) }},
		{"ReadAll", func(r io.Reader) { io.ReadAll(r) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := new(panicReader)
			if n, err := io.ReadFull(r, nil); n != 0 || err != nil || r.calls != 0 {
				t.Fatalf("empty ReadFull = %d, %v after %d calls", n, err, r.calls)
			}
			defer func() {
				if p := recover(); p != "read" || r.calls != 1 {
					t.Fatalf("panic = %v after %d calls", p, r.calls)
				}
			}()
			tc.call(r)
		})
	}
}

func TestReaderResults(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const proof = `import Go2Lean.Os
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

-- An opaque call may panic or exit, but a normal return still respects
-- the original count and error guarantees.
example (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerReadResult r p
    ⦃ fun (n, _, q) _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.size ∧ q.size = p.size; fun _ => True ⦄ := by
  vcgen
  all_goals simp_all

example (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ readerReadFullResult r p
    ⦃ fun (n, err, q) _ => (err = none ↔ n.toInt = p.size) ∧ q.size = p.size; fun _ => True ⦄ := by
  vcgen
  all_goals simp_all

-- ReadFull is safe without any assumption on the reader when p is empty.
example (r : Reader) (p : Slice UInt8) :
    ⦃ fun _ => p.data.size = 0 ⦄ readerReadFullResult r p
    ⦃ fun (n, err, _) _ => n.toInt = 0 ∧ err = none ⦄ := by
  vcgen
  all_goals simp_all <;> omega

example (r : Reader) (w : World) :
    (readerReadFullResult r default).run w = .ok ((0, none, default), w) := by
  rw [readerReadFullResult_run, ite_eq_left (by rfl)]

example (r : Reader) (p : Slice UInt8) (w : World) (e : GoError)
    (h : readerAbort w.tick r = some e) :
    (readerReadResult r p).run w = .error e ∧
    (readerReadFullResult r (Slice.ofList [0])).run w = .error e ∧
    (ioReadAllResult r).run w = .error e := by
  rw [readerReadResult_run, readerReadFullResult_run, ioReadAllResult_run,
    ite_eq_right (by decide), h]
  exact ⟨rfl, rfl, rfl⟩

-- On a normal return use the same tick for the data, count and error.
-- This includes the scratch bytes beyond the count on a short read.
example (r : Reader) (p : Slice UInt8) (w : World) (h : readerAbort w.tick r = none) :
    (readerReadResult r p).run w = (readerRead r p).run w ∧
    (readerReadFullResult r p).run w = (readerReadFull r p).run w ∧
    (ioReadAllResult r).run w = (ioReadAll r).run w := by
  simp only [readerReadResult_run, readerReadFullResult_run, ioReadAllResult_run, h, readerReadFull_run]
  split <;> simp_all

-- A successful Read consumes a tick even with an empty buffer. Dropping
-- its result cannot mask an exceptional outcome at the next tick.
example (r : Reader) (e : GoError) (ha : readerAbort 0 r = none)
    (hb : readerAbort 1 r = some e) :
    (do
      let _ ← readerReadResult r default
      ioReadAllResult r : GoIO _).run {} = .error e := by
  change Except.bind ((readerReadResult r default).run {tick := 0})
    (fun a => (ioReadAllResult r).run a.2) = _
  rw [readerReadResult_run]
  simp only [ha]
  change (ioReadAllResult r).run {tick := 1} = _
  rw [ioReadAllResult_run]
  simp only [hb]
`
	if out, err := runLeanFile(lean, proof, false); err != nil {
		t.Fatalf("reader results: %v\n%s", err, out)
	}
}
