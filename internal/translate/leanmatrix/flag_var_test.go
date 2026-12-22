package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
	"github.com/kitproj/go2lean/internal/translate/leanmatrix/testdata/flagvar"
)

func TestFlagVar(t *testing.T) {
	t.Parallel()
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	input, err := os.ReadFile(filepath.Join("testdata", "flagvar", "flagvar.go"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Sources(map[string][]byte{"flagvar.go": input}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(res.Gen)
	src.WriteString(`
private def agrees (args : Slice GoString) (initial : GoString)
    (expected : GoString × GoString × GoString × Int64 × Bool × Bool) : Bool :=
  match flagvar.Observe args initial with
  | .ok actual => actual == expected
  | .error _ => false
`)
	leanString := func(s string) string {
		return "(GoString.ofBytes " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ") + ")"
	}
	for _, args := range [][]string{
		nil,
		{"-name="},
		{"-name", "second"},
		{"--name=second", "-name=last", "-other=changed"},
		{"-name=second", "-unknown"},
		{"-name=second", "-help"},
		{"-name"},
		{"-name=-help"},
		{"--", "-name=ignored"},
		{"-name=\xff"},
	} {
		initial := "first\xff"
		name, def, other, count, ok, help := flagvar.Observe(args, initial)
		var argv []string
		for _, arg := range args {
			argv = append(argv, leanString(arg))
		}
		fmt.Fprintf(&src, "#guard agrees (.ofList [%s]) %s (%s, %s, %s, %d, %t, %t)\n",
			strings.Join(argv, ", "), leanString(initial), leanString(name),
			leanString(def), leanString(other), count, ok, help)
	}
	file := filepath.Join(t.TempDir(), "FlagVar.lean")
	if err := os.WriteFile(file, []byte(src.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = filepath.Join("..", "..", "..", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean comparison: %v\n%s", err, out)
	}
}
