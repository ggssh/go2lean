package diff

import (
	"path/filepath"
	"testing"
)

// s == nil on a slice, struct{} and defer in a nested block and in a loop give the results
// of Go (issue #928). randomsmall has programs that a generator made, which mix
// them.
func TestNilStructDefer(t *testing.T) {
	t.Parallel()
	const cases = 60
	for _, tt := range []struct {
		name  string
		funcs int // that the test calls
	}{{"slicenil", 37}, {"emptystruct", 11}, {"defernested", 13}, {"deferloop", 12}, {"inoutexpr", 7}, {"randomsmall", 42}, {"deferheap", 7}} {
		t.Run(tt.name, func(t *testing.T) {
			r, err := Run(filepath.Join("testdata", tt.name), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
			if err != nil {
				t.Fatal(err)
			}
			if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
				t.Fatalf("unexpected results: %+v", r)
			}
			if r.Calls != tt.funcs*cases {
				t.Errorf("%d calls of %d functions, want %d; skipped %v", r.Calls, r.Calls/cases, tt.funcs, r.Skipped)
			}
		})
	}
}
