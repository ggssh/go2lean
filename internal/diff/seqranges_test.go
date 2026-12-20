package diff

import (
	"path/filepath"
	"testing"
)

// A range loop over slices.All, slices.Values, maps.All, maps.Keys,
// maps.Values and the strings.*Seq iterators is the loop over the value (#45).
func TestSeqRanges(t *testing.T) {
	t.Parallel()
	const cases = 40
	rep, err := Run(filepath.Join("testdata", "seqranges"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 9*cases || len(rep.Skipped) != 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
