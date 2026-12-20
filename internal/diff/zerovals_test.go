package diff

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestZeroValues runs the functions of testdata/zerovals in Go and in the
// model (issue #388). Each one has a result that depends on the zero value
// being the Go zero value: a fixed array [2]byte has two elements, in make,
// new, var, a struct field, a missing key of a map, a type argument and a
// named type. The model gave an array with no elements for make([][2]byte, n).
func TestZeroValues(t *testing.T) {
	t.Parallel()
	const cases = 20
	rep, err := Run(filepath.Join("testdata", "zerovals"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < 30*cases/2 {
		t.Errorf("%d calls: too few functions ran (skipped %v)", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}

// proofOf is a proof of a function that returns the constant, with
// `Zero = .ok v := rfl`, as in the issue.
func proofOf(fn string, v bool) string {
	b := "false"
	if v {
		b = "true"
	}
	return "\ntheorem " + fn + "_proof : " + fn + ".spec := by\n  have eq : " + fn + " = .ok " + b +
		" := rfl\n  exact Std.triple_of fun _ => ⟨" + b + ", eq, by decide⟩\n"
}

// TestZeroMakeArrayProof is the regression test of issue #388: the model of
// `len(make([][2]byte, 1)[0][:]) == 2` is true, so the Lean kernel accepts
// the proof of the true contract and rejects the proof of the false one
// (`ensures !result`) that it accepted when the inner slice had no element.
func TestZeroMakeArrayProof(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "arrays338"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	end := "end " + res.Namespace
	body := strings.TrimSuffix(strings.TrimSpace(res.Gen), end)
	run := func(proof string) (string, error) {
		return runLeanFile(lean, body+proof+"\n"+end+"\n", false)
	}
	if out, err := run(proofOf("Right", true)); err != nil {
		t.Errorf("the proof of the true contract does not build: %v\n%s", err, out)
	}
	if out, err := run(proofOf("Zero", false)); err == nil {
		t.Errorf("the proof of the false contract `ensures !result` builds:\n%s", out)
	}
}
