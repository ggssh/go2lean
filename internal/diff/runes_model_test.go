package diff

import (
	"bytes"
	"fmt"
	"math/rand"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestRunesModel checks the wrappers directly. Normalize slices to lists,
// retaining all bytes including malformed UTF-8 and empty final fields.
func TestRunesModel(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.Runes
open Go2Lean

def emit {α : Type} [ToString α] (m : GoM α) : IO Unit := do
  match m with
  | .ok a => IO.println a
  | .error (.panic msg) => IO.println msg
  | .error _ => throw (IO.userError "unexpected error")

def checkRunes (a b : List UInt8) (n : GoInt) (c : UInt8) (r : Int32) : IO Unit := do
  let s := GoString.ofBytes a
  let t := GoString.ofBytes b
  let x := s.toSlice
  let y := t.toSlice
  let f := fun (v : Int32) => (pure (v == 120 || v == 65533) : GoM Bool)
  let g := fun (v : Int32) => (pure (if v == 120 then -1 else if v == 97 then 1114112 else v) : GoM Int32)
  emit (Std.stringsLastIndexByte s c)
  emit (Std.bytesLastIndexByte x c)
  emit (Std.stringsContainsRune s r)
  emit (Std.bytesContainsRune x r)
  emit (Std.stringsContainsAny s t)
  emit (Std.bytesContainsAny x t)
  emit (Std.stringsCompare s t)
  emit ((·.data.toList) <$> Std.stringsClone s)
  emit ((·.data.toList) <$> Std.bytesClone x)
  emit ((fun p => (p.1.data.toList, p.2)) <$> Std.stringsCutPrefix s t)
  emit ((fun p => (p.1.data.toList, p.2)) <$> Std.stringsCutSuffix s t)
  emit ((fun p => (p.1.data.toList, p.2)) <$> Std.bytesCutPrefix x y)
  emit ((fun p => (p.1.data.toList, p.2)) <$> Std.bytesCutSuffix x y)
  emit ((fun p => (p.1.data.toList, p.2.1.data.toList, p.2.2)) <$> Std.bytesCut x y)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.bytesSplitN x y n)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.bytesSplitAfterN x y n)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.bytesSplitAfter x y)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.stringsSplitAfterN s t n)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.stringsSplitAfter s t)
  let repl := (GoString.ofBytes [0,255]).toSlice
  emit ((·.data.toList) <$> Std.bytesReplace x y repl n)
  emit ((·.data.toList) <$> Std.bytesReplaceAll x y repl)
  emit ((·.data.toList) <$> Std.bytesRunes x)
  emit ((·.data.toList) <$> Std.bytesTrimFunc x f)
  emit ((·.data.toList) <$> Std.bytesTrimLeftFunc x f)
  emit ((·.data.toList) <$> Std.bytesTrimRightFunc x f)
  emit ((·.data.toList.map (·.data.toList)) <$> Std.bytesFieldsFunc x f)
  emit ((·.data.toList) <$> Std.bytesMap g x)
  emit (Std.bytesIndexFunc x f)
  emit (Std.bytesLastIndexFunc x f)
  emit (Std.bytesContainsFunc x f)
  emit (Std.stringsContainsFunc s f)

def checkAppend (i : Int64) (u : UInt64) (base : GoInt) (b : Bool) : IO Unit := do
  let dst := (GoString.ofBytes [255,0]).toSlice
  emit ((·.data.toList) <$> Std.strconvAppendInt dst i base)
  emit ((·.data.toList) <$> Std.strconvAppendUint dst u base)
  emit ((·.data.toList) <$> Std.strconvAppendBool dst b)

def main : IO Unit := do
`)
	lit := func(s any) string { return strings.ReplaceAll(fmt.Sprint(s), " ", ", ") }
	parts := func(xs [][]byte) string {
		var ps []string
		for _, x := range xs {
			ps = append(ps, lit(x))
		}
		return "[" + strings.Join(ps, ", ") + "]"
	}
	strParts := func(xs []string) string {
		var ps [][]byte
		for _, x := range xs {
			ps = append(ps, []byte(x))
		}
		return parts(ps)
	}
	put := func(v any) { fmt.Fprintln(&want, v) }
	cut := func(x []byte, ok bool) { fmt.Fprintf(&want, "(%s, %t)\n", lit(x), ok) }
	cutStr := func(s string, ok bool) { cut([]byte(s), ok) }
	f := func(v rune) bool { return v == 'x' || v == '�' }
	g := func(v rune) rune {
		switch v {
		case 'x':
			return -1
		case 'a':
			return 0x110000
		}
		return v
	}
	check := func(s, t string, n int, c byte, r rune) {
		x, y := []byte(s), []byte(t)
		fmt.Fprintf(&src, "  checkRunes %s %s (%d) %d (%d)\n", lit(x), lit(y), n, c, r)
		put(strings.LastIndexByte(s, c))
		put(bytes.LastIndexByte(x, c))
		put(strings.ContainsRune(s, r))
		put(bytes.ContainsRune(x, r))
		put(strings.ContainsAny(s, t))
		put(bytes.ContainsAny(x, t))
		put(strings.Compare(s, t))
		put(lit([]byte(strings.Clone(s))))
		put(lit(bytes.Clone(x)))
		cutStr(strings.CutPrefix(s, t))
		cutStr(strings.CutSuffix(s, t))
		cut(bytes.CutPrefix(x, y))
		cut(bytes.CutSuffix(x, y))
		before, after, ok := bytes.Cut(x, y)
		fmt.Fprintf(&want, "(%s, (%s, %t))\n", lit(before), lit(after), ok)
		put(parts(bytes.SplitN(x, y, n)))
		put(parts(bytes.SplitAfterN(x, y, n)))
		put(parts(bytes.SplitAfter(x, y)))
		put(strParts(strings.SplitAfterN(s, t, n)))
		put(strParts(strings.SplitAfter(s, t)))
		repl := []byte{0, 255}
		put(lit(bytes.Replace(x, y, repl, n)))
		put(lit(bytes.ReplaceAll(x, y, repl)))
		put(lit(bytes.Runes(x)))
		put(lit(bytes.TrimFunc(x, f)))
		put(lit(bytes.TrimLeftFunc(x, f)))
		put(lit(bytes.TrimRightFunc(x, f)))
		put(parts(bytes.FieldsFunc(x, f)))
		put(lit(bytes.Map(g, x)))
		put(bytes.IndexFunc(x, f))
		put(bytes.LastIndexFunc(x, f))
		put(bytes.ContainsFunc(x, f))
		put(strings.ContainsFunc(s, f))
	}
	check("", "", 0, 0, -1)
	check("xxaxxx", "xx", -1, 'x', 'x')
	check("a😀a\xff", "", 2, 0x80, '�')
	check("\x00\xff\xc2x", "�", 1, 0, '�')
	check("éé", "é", -2, 0xa9, 'é')
	check("aaaaa", "aa", 0, 'a', 0x110000)
	rng := rand.New(rand.NewSource(476))
	for range 24 {
		x := make([]byte, rng.Intn(18)+1)
		rng.Read(x)
		x[rng.Intn(len(x))] = 'x'
		check(string(x), string(x[:rng.Intn(len(x)+1)]), rng.Intn(7)-2, x[rng.Intn(len(x))], rune(rng.Intn(256)))
	}
	dst := []byte{255, 0}
	appendResult := func(fn func() []byte) {
		defer func() {
			if v := recover(); v != nil {
				put(v)
			}
		}()
		put(lit(fn()))
	}
	for _, base := range []int{-1, 0, 1, 2, 8, 10, 16, 36, 37} {
		for _, i := range []int64{-1 << 63, 0, 1<<63 - 1, int64(rng.Uint64())} {
			u, b := uint64(i), i < 0
			fmt.Fprintf(&src, "  checkAppend (%d) %d (%d) %t\n", i, u, base, b)
			appendResult(func() []byte { return strconv.AppendInt(dst, i, base) })
			appendResult(func() []byte { return strconv.AppendUint(dst, u, base) })
			put(lit(strconv.AppendBool(dst, b)))
		}
	}
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	if got != want.String() {
		lines := strings.Split(got, "\n")
		for i, line := range strings.Split(want.String(), "\n") {
			if i >= len(lines) {
				t.Fatalf("missing output at line %d", i+1)
			}
			if line != lines[i] {
				t.Fatalf("line %d: Go %q Lean %q", i+1, line, lines[i])
			}
		}
		t.Fatal("extra Lean output")
	}
}
