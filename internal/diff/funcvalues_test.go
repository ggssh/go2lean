package diff

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestFuncValues(t *testing.T) {
	t.Parallel()
	const cases = 16
	r, err := Run(filepath.Join("testdata", "funcvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 6*cases || len(r.Failed)+len(r.Skipped)+len(r.Mismatches) != 0 || len(r.Unknown) != 2*cases {
		t.Fatalf("unexpected results: %+v", r)
	}
	for _, u := range r.Unknown {
		if !strings.HasPrefix(u.Call, "Ties") || !slices.Contains(u.Placeholders, "unstableOrder") || u.Go == "panic" || u.Lean == "panic" {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	for _, name := range []string{"sortSliceStable", "slicesSortStableFunc", "sortSearch", "slicesIndexFunc", "slicesContainsFunc", "slicesDeleteFunc"} {
		if c := r.Coverage["Std."+name]; c == nil || c.Compared < cases {
			t.Errorf("%s: expected at least %d comparisons, got %+v", name, cases, c)
		}
	}
}

// The two entry points used to be definitionally equal, so unfolding
// bypassed the weaker specification and proved a false tie order (#521).
func TestUnstableSortOpaque(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const source = `import Go2Lean.Funcs
open Go2Lean

example (s : Slice Int64) (lt : Int64 → Int64 → GoM Bool)
    (cmp : Int64 → Int64 → GoM GoInt) : True := by
  fail_if_success
    have : Std.sortSlice s lt = Std.sortSliceStable s lt := by rfl
  fail_if_success
    have : Std.slicesSortFunc s cmp = Std.slicesSortStableFunc s cmp := by rfl
  trivial
`
	if out, err := runLeanFile(dir, source, false); err != nil {
		t.Fatalf("opaque sort: %v\n%s", err, out)
	}
}
