package diff

import (
	"path/filepath"
	"runtime"
	"testing"
)

// TestFloatConv is the differential test of issue #145: a conversion of a
// float64 or a float32 to each integer type, on the limits of each type
// (floatEdges) and on random values. A value that fits is exact in the
// model. For a value out of range, or NaN, Go gives a value that depends on
// the machine, and the model does not know it (floatOutInt32 and the
// others are opaque); their compiled stand-ins give what amd64 gives, or
// what arm64 gives on arm64, so the test compares those too, on those two
// machines. Before the fix, int32(3.6e9) was
// -694967296 in the model, and 55 of 120 calls differed.
func TestFloatConv(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	if runtime.GOARCH != "amd64" && runtime.GOARCH != "arm64" {
		t.Skip("the compiled stand-ins of a conversion out of range give what amd64 or arm64 gives")
	}
	rep, err := Run(filepath.Join("testdata", "floatconv"), Options{LeanDir: lean, Cases: 80, Seed: 3})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 || len(rep.Skipped) > 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls", rep.Calls)
}
