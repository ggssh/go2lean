package diff

import (
	"encoding/csv"
	"fmt"
	"io"
	"math/rand"
	"strings"
	"testing"
)

// Compare the first Read only. Even on a parse error a caller can observe
// the fields completed before the malformed field.
func TestCSVRead(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	inputs := []string{
		"", "\n", "\r", "\r\n\n\r", "\r\ra", "\r\r\n", "\n\n \t\n", "\r\na,b\nc,d",
		",", ",,", "a,", "a,b,\r", "a\rb,c", "a,b\r\nc,d,e", "\n1\n\"invalid",
		`""`, `""""`, `"a,b","c""d"`, "\"ab\r\ncd\n\nef\",g", "\"a\"\r",
		`"" `, ` "a"`, `abs"cd`, `"abc`, `"abc""`, `"abc"x`, `a,b,c"d`,
		"a,\"b\nc", "ok,\"b\" \r\n", "ok,\"x\"\ry", "a,\xff,\x00", "\"\x80\xfe\",é",
	}
	rng := rand.New(rand.NewSource(605))
	const alphabet = "a,\r\n\" \xff"
	for range 60 {
		b := make([]byte, rng.Intn(24))
		for i := range b {
			b[i] = alphabet[rng.Intn(len(alphabet))]
		}
		inputs = append(inputs, string(b))
	}

	var src strings.Builder
	src.WriteString(`import Go2Lean.CsvRead
open Go2Lean Std.WP
set_option experimental.vcgen true

example (s : GoString) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ Std.csvRead s
    ⦃ fun (xs, err) => err = none → 0 < xs.size ⦄ := by
  vcgen
  simp_all

def check (i : Nat) (s : GoString) : IO Unit := do
  let .ok (xs, err) := Std.csvRead s | throw (IO.userError "Read panicked")
  let fields := xs.data.toList.map fun f => f.data.toList
  IO.println s!"RESULT {i} {err.isSome} {Err.isSentinel err "io.EOF"} {fields}"

def main : IO Unit := do
`)
	for i, s := range inputs {
		fmt.Fprintf(&src, "  check %d %s\n", i, stringValue(s).leanLit)
	}
	// Split CRLF across the default bufio.Reader buffer boundary.
	fmt.Fprintf(&src, "  check %d (GoString.ofString (String.ofList (List.replicate 4095 'x') ++ \"\\r\\ny\"))\n", len(inputs))
	inputs = append(inputs, strings.Repeat("x", 4095)+"\r\ny")

	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, s := range inputs {
		record, err := csv.NewReader(strings.NewReader(s)).Read()
		fields := make([]string, len(record))
		for j, f := range record {
			fields[j] = strings.ReplaceAll(fmt.Sprint([]byte(f)), " ", ", ")
		}
		want := fmt.Sprintf("%t %t [%s]", err != nil, err == io.EOF, strings.Join(fields, ", "))
		if got[i] != want {
			t.Errorf("Read(%q): Go %s, Lean %s", s, want, got[i])
		}
	}
}
