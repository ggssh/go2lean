package diff

import (
	"path/filepath"
	"testing"
)

func TestSliceBaseOnce(t *testing.T) {
	t.Parallel()
	const cases = 3
	r, err := Run(filepath.Join("testdata", "slicebase"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 9*cases || len(r.Mismatches)+len(r.Unknown)+len(r.Failed)+len(r.Skipped) != 0 {
		t.Fatalf("slice evaluation: %+v", r)
	}
}
