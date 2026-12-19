package diff

import (
	"path/filepath"
	"testing"
)

// A function with a loop and a uint64 map key: the generator for small
// values must not divide by zero for the 64-bit unsigned type.
func TestMapKeys(t *testing.T) {
	t.Parallel()
	const cases = 20
	rep, err := Run(filepath.Join("testdata", "mapkeys"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != cases || len(rep.Skipped) != 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
