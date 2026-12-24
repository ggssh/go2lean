package diff

import (
	"path/filepath"
	"testing"
)

// Function literals that change the variables around them (issue #928) have
// the results of Go. The new functions of the literals are not called by
// themselves: they are in Skipped.
func TestClosureLift(t *testing.T) {
	t.Parallel()
	const cases = 60
	r, err := Run(filepath.Join("testdata", "closurelift"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 20 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d: a function of the test is not translated", r.Calls, want)
	}
}
