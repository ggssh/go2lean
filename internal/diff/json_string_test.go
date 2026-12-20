package diff

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

// TestJSONString compares the exact bytes and error presence. The model
// deliberately leaves error details opaque. A nonzero initial destination
// distinguishes JSON null and invalid input from the empty JSON string.
func TestJSONString(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	inputs := []string{
		"", "null", " \tnull\r\n", "null 1", "true", "42", "[]", "{}", "NaN",
		"\"\"", " \"ab\" \n", "\"a\" \"b\"", "\"\n\"", "\"\xff\x80�\"",
		"<>&\\\"\b\f\r\n\t\x00\x1f\u2028\u2029", "😀é", "\xfe\xff",
		`"\uD800\uDC00"`, `"\ud83D\ude00"`, `"\ud800\ud800\udc00"`,
		`"\udfffabc"`, `"\ud800\u0041"`, `"\ud800\uXY00"`, `"\u12"`,
		`"\b\f\n\r\t\/\"\\"`, `"\'"`, `"\x00"`, `"\u0000"`, `"\uFFFD"`,
	}
	rng := rand.New(rand.NewSource(471))
	for range 24 {
		b := make([]byte, rng.Intn(20))
		rng.Read(b)
		inputs = append(inputs, string(b), "\""+string(b)+"\"")
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Json
open Go2Lean

def check (i : Nat) (s : GoString) : IO Unit := do
  let .ok (enc, none) := Std.jsonMarshalString s | throw (IO.userError "marshal")
  let old := GoString.ofList [111, 108, 100]
  let .ok (err, dst) := Std.jsonUnmarshalString s.toSlice old | throw (IO.userError "unmarshal")
  let .ok (none, back) := Std.jsonUnmarshalString enc old | throw (IO.userError "round trip")
  IO.println s!"RESULT {i} {enc.data.toList} {err.isSome} {dst.data.toList} {back.data.toList}"

def main : IO Unit := do
`)
	literal := func(b []byte) string { return strings.ReplaceAll(fmt.Sprint(b), " ", ", ") }
	var want []string
	for i, s := range inputs {
		fmt.Fprintf(&src, "  check %d %s\n", i, stringValue(s).leanLit)
		enc, err := json.Marshal(s)
		if err != nil {
			t.Fatal(err)
		}
		dst, back := "old", "old"
		failed := json.Unmarshal([]byte(s), &dst) != nil
		if err := json.Unmarshal(enc, &back); err != nil {
			t.Fatal(err)
		}
		want = append(want, fmt.Sprintf("%s %t %s %s", literal(enc), failed, literal([]byte(dst)), literal([]byte(back))))
	}
	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("input %q: Go %s, Lean %s", inputs[i], w, got[i])
		}
	}
}
