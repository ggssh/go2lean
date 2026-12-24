package diff

import (
	"path/filepath"
	"testing"
)

// The methods of a generic type give their writes to the caller, as Go does
// (issue #955). The methods themselves are in Skipped: the test cannot make a
// value of a type parameter.
func TestGenericMethodWrites(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "genericmethods"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 9 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d: a function of the test is not translated", r.Calls, want)
	}
}
