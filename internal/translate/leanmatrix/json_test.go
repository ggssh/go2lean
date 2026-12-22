package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
	fixture "github.com/kitproj/go2lean/internal/translate/testdata/jsonmarshaltext"
)

// TestTranslatedJSONMarshalText compares end-to-end dispatch, including Go's
// choice of the text method over a pointer-only JSON method on a boxed value.
func TestTranslatedJSONMarshalText(t *testing.T) {
	t.Parallel()
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	input, err := os.ReadFile(filepath.Join("..", "testdata", "jsonmarshaltext", "input.go"))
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

def check (i : Nat) (s : GoString) (fail : Bool) : IO Unit := do
  let .ok (out, bad) := jsonmarshaltext.Encode s fail
    | throw (IO.userError "translated text encode")
  IO.println s!"RESULT {i} {out.data.toList} {bad}"

def checkID (i : Nat) (a b : UInt8) : IO Unit := do
  let .ok out := jsonmarshaltext.EncodeID a b
    | throw (IO.userError "translated array text encode")
  IO.println s!"RESULT {i} {out.data.toList}"

def main : IO Unit := do
`)
	literal := func(b []byte) string { return strings.ReplaceAll(fmt.Sprint(b), " ", ", ") }
	var want []string
	for _, s := range []string{"", "alpha", "<>&\x00\u2028\u2029", "\xff\xfe😀é", "\t\n\"\\"} {
		for _, fail := range []bool{false, true} {
			fmt.Fprintf(&src, "  check %d (GoString.ofList %s) %t\n", len(want), literal([]byte(s)), fail)
			out, bad := fixture.Encode(s, fail)
			want = append(want, fmt.Sprintf("%s %t", literal(out), bad))
		}
	}
	for _, id := range [][2]byte{{0, 0}, {255, 128}, {1, 10}} {
		fmt.Fprintf(&src, "  checkID %d %d %d\n", len(want), id[0], id[1])
		want = append(want, literal(fixture.EncodeID(id[0], id[1])))
	}
	file := filepath.Join(t.TempDir(), "JSONMarshalText.lean")
	if err := os.WriteFile(file, []byte(src.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", "--run", file)
	cmd.Dir = filepath.Join("..", "..", "..", "lean")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("Lean: %v\n%s", err, out)
	}
	for i, w := range want {
		line := fmt.Sprintf("RESULT %d %s", i, w)
		if !strings.Contains("\n"+string(out), "\n"+line+"\n") {
			t.Errorf("missing %q in Lean output:\n%s", line, out)
		}
	}
}
