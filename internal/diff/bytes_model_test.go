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

// TestBytesModel compares complete slices where examples/textbytes checks
// only their length or first element. Keep arbitrary bytes, including
// malformed UTF-8, as decimal lists on both sides.
func TestBytesModel(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	literal := func(b []byte) string {
		return strings.ReplaceAll(fmt.Sprint(b), " ", ", ")
	}
	lists := func(parts [][]byte) string {
		var ss []string
		for _, part := range parts {
			ss = append(ss, literal(part))
		}
		return "[" + strings.Join(ss, ", ") + "]"
	}
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.Bytes
open Go2Lean

def parts (xs : Slice (Slice UInt8)) := xs.data.toList.map (·.data.toList)

def checkBytes (a b : List UInt8) : IO Unit := do
  let s := GoString.toSlice (GoString.ofBytes a)
  let sep := GoString.toSlice (GoString.ofBytes b)
  let .ok fields := Std.bytesFields s | throw (IO.userError "Fields")
  let .ok split := Std.bytesSplit s sep | throw (IO.userError "Split")
  let .ok joined := Std.bytesJoin fields sep | throw (IO.userError "Join")
  let .ok trimmed := Std.bytesTrimPrefix s sep | throw (IO.userError "TrimPrefix")
  let .ok lower := Std.bytesToLower s | throw (IO.userError "ToLower")
  let .ok upper := Std.bytesToUpper s | throw (IO.userError "ToUpper")
  let .ok eq := Std.bytesEqualFold s sep | throw (IO.userError "EqualFold")
  IO.println s!"{lower.data.toList} {upper.data.toList} {eq}"
  IO.println s!"{parts fields} {parts split} {joined.data.toList} {trimmed.data.toList}"

def main : IO Unit := do
`)
	check := func(s, sep []byte) {
		fmt.Fprintf(&src, "  checkBytes %s %s\n", literal(s), literal(sep))
		fmt.Fprintln(&want, literal(bytes.ToLower(s)), literal(bytes.ToUpper(s)), bytes.EqualFold(s, sep))
		fields := bytes.Fields(s)
		fmt.Fprintln(&want, lists(fields), lists(bytes.Split(s, sep)),
			literal(bytes.Join(fields, sep)), literal(bytes.TrimPrefix(s, sep)))
	}
	check(nil, nil)
	check(nil, []byte{0})
	check([]byte("Kelvin"), []byte("kelvin"))
	check([]byte("Σςσ"), []byte("σσΣ"))
	check([]byte("straße"), []byte("STRASSE"))
	check([]byte{0xff}, []byte("�"))
	check([]byte("aaaaa"), []byte("aa"))
	check([]byte("::a::::b::"), []byte("::"))
	check([]byte("\u00a0a\u3000b\t\n\xff\x00"), nil)
	check([]byte("\xff\xe2\x82\xff"), []byte{255})
	rng := rand.New(rand.NewSource(434))
	for range 24 {
		s := make([]byte, rng.Intn(20))
		rng.Read(s)
		for i := range s {
			if rng.Intn(4) == 0 {
				s[i] = ' '
			}
		}
		check(s, s[:rng.Intn(min(len(s), 3)+1)])
	}
	// The Go and Lean panic values include the package name. Evaluate
	// overflow with two bytes so Go rejects it before allocating.
	if strconv.IntSize == 64 {
		maxInt := int(^uint(0) >> 1)
		for _, tc := range []struct {
			b []byte
			n int
		}{
			{[]byte{1, 2}, -1}, {[]byte{1, 2}, 0}, {[]byte{1, 2}, 2},
			{[]byte{1, 2}, maxInt}, {nil, maxInt}, {nil, -1},
		} {
			fmt.Fprintf(&src, `  match Std.bytesRepeat (Slice.ofList %s) (%d) with
  | .ok b => IO.println b.data.toList
  | .error (.panic msg) => IO.println msg
  | .error _ => throw (IO.userError "Repeat")
`, literal(tc.b), tc.n)
			func() {
				defer func() {
					if msg := recover(); msg != nil {
						fmt.Fprintln(&want, msg)
					}
				}()
				fmt.Fprintln(&want, literal(bytes.Repeat(tc.b, tc.n)))
			}()
		}
	}
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	if got != want.String() {
		t.Errorf("Go and Lean disagree:\nGo:\n%sLean:\n%s", want.String(), got)
	}
}
