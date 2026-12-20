package diff

import (
	"bufio"
	"bytes"
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestScannerLines compares the full token bytes, text and sentinel identity,
// including the observations before Scan and after it returns false. Go's
// scanner can emit its buffered prefix on a retry after ErrTooLong.
func TestScannerLines(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	// Encode long runs compactly to exercise the real 64 KiB boundary
	// without passing a 65536-element literal to Lean's elaborator.
	literal := func(s string) string {
		var runs []string
		for len(s) > 0 {
			n := 1
			for n < len(s) && s[n] == s[0] {
				n++
			}
			runs = append(runs, fmt.Sprintf("List.replicate %d %d", n, s[0]))
			s = s[n:]
		}
		if len(runs) == 0 {
			return "[]"
		}
		return "(" + strings.Join(runs, " ++ ") + ")"
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Scanner
open Go2Lean

def observe (label : String) (s : Scanner) (expected : List UInt8) (err : Bool) : IO Unit := do
  let token := expected.toArray
  unless (Std.scannerBytes s).data == token && (Std.scannerText s).data == token do
    throw (IO.userError (label ++ ": wrong token"))
  let e := Std.scannerErr s
  unless e.isSome == err && Err.isSentinel e "bufio.ErrTooLong" == err do
    throw (IO.userError (label ++ ": wrong error identity"))
  if err then
    unless goShow (Err.textOf e) == "bufio.Scanner: token too long" do
      throw (IO.userError (label ++ ": wrong error message"))

def test (label : String) (input : List UInt8) (expected : List (Bool × List UInt8 × Bool)) :
    IO Unit := do
  let some s ← (match Std.bufioNewScanner (GoString.toSlice (GoString.ofBytes input)) with
    | .ok s => pure s
    | _ => throw (IO.userError label)) | throw (IO.userError label)
  observe label s [] false
  let mut current := s
  for (ok, token, err) in expected do
    let .ok (found, some next) := Std.scannerScanP (some current) | throw (IO.userError label)
    unless found == ok do
      throw (IO.userError (label ++ ": wrong Scan result"))
    observe label next token err
    current := next

def main : IO Unit := do
`)
	const limit = bufio.MaxScanTokenSize
	for i, input := range []string{
		"", "\n", "\r", "\r\n\n", "a\r\rb\r\r\n\x00\xff\r", "é\nlast",
		strings.Repeat("a", limit-1),
		strings.Repeat("b", limit-1) + "\nnext",
		"before\n" + strings.Repeat("x", limit-1) + "\nafter",
		strings.Repeat("c", limit-2) + "\r\n",
		strings.Repeat("d", limit-1) + "\r\n",
		strings.Repeat("e", limit),
		strings.Repeat("f", limit) + "\nnext",
		"first\n" + strings.Repeat("g", limit+1) + "\n",
	} {
		sc := bufio.NewScanner(strings.NewReader(input))
		bs := bufio.NewScanner(bytes.NewReader([]byte(input)))
		if sc.Text() != "" || sc.Err() != nil || len(sc.Bytes()) != 0 {
			t.Fatalf("unexpected initial state in case %d", i)
		}
		var expected []string
		for stopped := 0; stopped < 3; {
			ok := sc.Scan()
			if bs.Scan() != ok || bs.Text() != sc.Text() || bs.Err() != sc.Err() ||
				string(sc.Bytes()) != sc.Text() || string(bs.Bytes()) != bs.Text() {
				t.Fatalf("Go readers disagree in case %d", i)
			}
			if sc.Err() != nil && sc.Err() != bufio.ErrTooLong {
				t.Fatal(sc.Err())
			}
			expected = append(expected, fmt.Sprintf("(%t, %s, %t)", ok, literal(sc.Text()), sc.Err() == bufio.ErrTooLong))
			if !ok {
				stopped++
			}
		}
		fmt.Fprintf(&src, "  test \"case %d\" %s [%s]\n", i, literal(input), strings.Join(expected, ", "))
	}
	if _, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatal(err)
	}
}
