package diff

import (
	"path/filepath"
	"testing"
)

// TestReadInto is the differential test of issue #141: a read into a slice
// that a caller gives (r.Read(buf), b.Read(buf[1:]), utf8.EncodeRune(p, c))
// writes the caller's memory. Before the fix, the function did not give
// the slice back, so a caller kept its old bytes in the model, and Go had
// the new ones: Caller gave 0 in Lean and the first byte of s in Go.
func TestReadInto(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "readinto"), Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}
