package diff

import (
	"path/filepath"
	"testing"
)

func TestSlicesCallbacks(t *testing.T) {
	t.Parallel()
	const cases = 20
	rep, err := Run(filepath.Join("testdata", "slicescallbacks"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 6*cases || len(rep.Skipped) != 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	if len(rep.Unknown) != 0 {
		t.Fatalf("expected exact comparisons, got %v", rep.Unknown)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
