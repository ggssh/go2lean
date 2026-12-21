package diff

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
	fixture "github.com/kitproj/go2lean/internal/translate/testdata/jsoncollections"
)

// Compare the translated calls as well as the complete contents of the model
// destinations after decoding. A later syntax error must prevent earlier
// writes, while a type error in a valid array or object must retain them.
func TestJSONCollections(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	fixtureFile := filepath.Join("..", "translate", "testdata", "jsoncollections", "input.go")
	input, err := os.ReadFile(fixtureFile)
	if err != nil {
		t.Fatal(err)
	}
	gen, err := translate.Sources(map[string][]byte{"input.go": input}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(gen.Gen)
	src.WriteString(`
open Go2Lean

def check (i : Nat) (data : Slice UInt8) : IO Unit := do
  let .ok (size, last, sbad) := jsoncollections.DecodeSlice data
    | throw (IO.userError "translated slice decode")
  let .ok (x, keep, nilMap, mbad) := jsoncollections.DecodeMap data
    | throw (IO.userError "translated map decode")
  let .ok (_, strings) := Std.jsonUnmarshalStringSlice data default
    | throw (IO.userError "slice decode")
  let old : GoMap GoString GoString := GoMap.ofList [(.ofString "keep", .ofString "old")]
  let .ok (_, dst) := Std.jsonUnmarshalStringMap data old
    | throw (IO.userError "map decode")
  let .ok (enc, none) := jsoncollections.EncodeMap dst
    | throw (IO.userError "translated map encode")
  IO.println s!"RESULT {i} {size} {last.data.toList} {sbad} {x.data.toList} {keep.data.toList} {nilMap} {mbad} {enc.data.toList} {strings.data.toList.map (·.data.toList)}"

def checkEncode (i : Nat) (entries : List (GoString × GoString)) : IO Unit := do
  let .ok (bs, none) := jsoncollections.EncodeMap (GoMap.ofList entries)
    | throw (IO.userError "map encode")
  IO.println s!"RESULT {i} {bs.data.toList}"

def checkDepth (i n : Nat) : IO Unit := do
  let bs := [123, 34, 120, 34, 58] ++ List.replicate n 91 ++ [48] ++
    List.replicate n 93 ++ [125]
  let data := (GoString.ofBytes bs).toSlice
  let .ok (e, dst) := Std.jsonUnmarshalStringMap data default
    | throw (IO.userError "depth")
  IO.println s!"RESULT {i} {e.isSome} {dst.live}"

def main : IO Unit := do
`)
	inputs := []string{
		"", "null", " \tnull\r\n", "null 1", "true", "-42.25e+2", "01", `"text"`,
		"[]", "{}", "[null]", `[""]`, `["a",null,"b"]`, `["a",1,{"a":[true,false,null,0.2E-5]},["b"],"c"]`,
		`["a",1,]`, `["a", 1e+]`, `["a",.2]`, `["a",00]`, `["a","\x00"]`,
		`["\b\f\n\r\t\/\u0022","\ud800","\ud83d\ude00"]`, "[\"\xff\x80�\"]",
		`{"x":"long","x":null}`, `{"x":"long","x":1}`, `{"x":1,"x":"later"}`,
		`{"x":"new","ignore":[1,2,3],"keep":"override","tail":{}}`,
		`{"keep":"new","extra":1e99999999}`, `{"keep":"new","extra":{"k":[false,0,-0.0e-0]}}`,
		`{"keep":"new","extra":{"k":[false,0,-0.0e-0,]}}`, `{"keep":"new",}`,
		`{"x":"new"} {}`, `{"x":"new"}` + "\v", `{"keep":"new","extra":nulL}`,
		`{"\u0078":"x", "x": "y", "z":"<>&\u2028\u2029", "a":"é", "\ud800":"\udfff"}`,
		"{\"\xff\":\"\xfe\",\"�\":\"a\"}",
	}
	literal := func(b []byte) string { return strings.ReplaceAll(fmt.Sprint(b), " ", ", ") }
	var want []string
	for i, in := range inputs {
		fmt.Fprintf(&src, "  check %d %s.toSlice\n", i, stringValue(in).leanLit)
		n, last, sfail := fixture.DecodeSlice([]byte(in))
		x, keep, nilMap, mfail := fixture.DecodeMap([]byte(in))
		var sl []string
		_ = json.Unmarshal([]byte(in), &sl)
		var elems []string
		for _, s := range sl {
			elems = append(elems, literal([]byte(s)))
		}
		m := map[string]string{"keep": "old"}
		_ = json.Unmarshal([]byte(in), &m)
		encoded, err := json.Marshal(m)
		if err != nil {
			t.Fatal(err)
		}
		want = append(want, fmt.Sprintf("%d %s %t %s %s %t %t %s [%s]", n, literal([]byte(last)), sfail,
			literal([]byte(x)), literal([]byte(keep)), nilMap, mfail, literal(encoded), strings.Join(elems, ", ")))
	}
	for _, n := range []int{9999, 10000} {
		fmt.Fprintf(&src, "  checkDepth %d %d\n", len(want), n)
		input := "{\"x\":" + strings.Repeat("[", n) + "0" + strings.Repeat("]", n) + "}"
		var m map[string]string
		err := json.Unmarshal([]byte(input), &m)
		want = append(want, fmt.Sprintf("%t %t", err != nil, m != nil))
	}
	keys := []string{"�", "\xff", "a", "\x80", "A", "<", "\x00"}
	entries := make([]string, 0, len(keys))
	m := make(map[string]string, len(keys))
	for _, k := range keys {
		v := "\xff" + k + "&\u2029"
		m[k] = v
		entries = append(entries, "("+stringValue(k).leanLit+", "+stringValue(v).leanLit+")")
	}
	fmt.Fprintf(&src, "  checkEncode %d [%s]\n", len(want), strings.Join(entries, ", "))
	encoded, err := fixture.EncodeMap(m)
	if err != nil {
		t.Fatal(err)
	}
	want = append(want, literal(encoded))
	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("case %d: Go %s, Lean %s", i, w, got[i])
		}
	}
}
