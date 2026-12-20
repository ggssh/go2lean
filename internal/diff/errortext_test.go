package diff

import (
	"path/filepath"
	"testing"
)

func TestErrorText(t *testing.T) {
	t.Parallel()
	const cases = 24
	r, err := Run(filepath.Join("testdata", "errortext"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact messages: %+v", r)
	}
}
