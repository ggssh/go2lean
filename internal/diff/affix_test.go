package diff

import (
	"path/filepath"
	"testing"
)

func TestAffix(t *testing.T) {
	t.Parallel()
	const cases = 30
	rep, err := Run(filepath.Join("testdata", "affix"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 2*cases || len(rep.Skipped) != 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
