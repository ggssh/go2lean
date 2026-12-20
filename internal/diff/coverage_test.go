package diff

import (
	"bytes"
	"strings"
	"testing"
)

func table(t *testing.T, s string) CoverageTable {
	t.Helper()
	c, err := ParseCoverageTSV(strings.NewReader(s))
	if err != nil {
		t.Fatal(err)
	}
	return c
}

func TestCoverageRoundTripAndMerge(t *testing.T) {
	a := table(t, "# x\nStd.a\t10\t6\t3\t1\nStd.b\t2\t2\t0\t0\n")
	a.Add(table(t, "Std.a\t5\t0\t5\t0\nStd.c\t1\t0\t1\t0\n"))
	if c := a["Std.a"]; *c != (Coverage{Reached: 15, Compared: 6, Unknown: 8, Differed: 1}) {
		t.Errorf("sum: %+v", *c)
	}
	var buf bytes.Buffer
	if err := a.WriteTSV(&buf, "merged\nby a test"); err != nil {
		t.Fatal(err)
	}
	b := table(t, buf.String())
	if len(b) != 3 || *b["Std.c"] != *a["Std.c"] {
		t.Errorf("round trip: %s", buf.String())
	}
	for _, bad := range []string{"Std.a\t1\t2\n", "Std.a\t1\tx\t0\t0\n", "Std.a\t1\t1\t1\t0\n"} {
		if _, err := ParseCoverageTSV(strings.NewReader(bad)); err == nil {
			t.Errorf("%q: no error", bad)
		}
	}
}

// An unknown call is never a compared call, and a regression is found.
func TestCoverageRegressions(t *testing.T) {
	base := table(t, "Std.exact\t10\t10\t0\t0\nStd.part\t10\t4\t6\t0\nStd.opaque\t3\t0\t3\t0\nStd.gone\t2\t2\t0\t0\n")
	// The same: no loss, and nothing to say.
	if bad := base.Regressions(base, false); len(bad) != 0 {
		t.Errorf("same: %v", bad)
	}
	now := table(t, "Std.exact\t10\t0\t10\t0\nStd.part\t10\t3\t7\t0\nStd.opaque\t3\t0\t3\t0\nStd.new\t1\t1\t0\t0\n")
	bad := strings.Join(now.Regressions(base, false), "\n")
	for _, want := range []string{"Std.exact: compared calls 10 -> 0", "Std.part: compared calls 4 -> 3", "Std.gone: 2 compared calls in the baseline, and no call reaches it"} {
		if !strings.Contains(bad, want) {
			t.Errorf("missing %q in\n%s", want, bad)
		}
	}
	if strings.Contains(bad, "Std.opaque") || strings.Contains(bad, "Std.new") {
		t.Errorf("not a loss:\n%s", bad)
	}
	// A run of one package does not reach every model.
	if p := strings.Join(now.Regressions(base, true), "\n"); strings.Contains(p, "Std.gone") {
		t.Errorf("partial: %s", p)
	}
	// A difference is a loss, even for a model that was not compared.
	diff := table(t, "Std.opaque\t3\t0\t2\t1\n")
	if bad := diff.Regressions(base, true); len(bad) != 1 || !strings.Contains(bad[0], "differ") {
		t.Errorf("differ: %v", bad)
	}
	// More compared calls and new models are improvements, not losses.
	better := table(t, "Std.exact\t12\t12\t0\t0\nStd.part\t10\t9\t1\t0\nStd.opaque\t3\t0\t3\t0\nStd.gone\t2\t2\t0\t0\nStd.new\t1\t1\t0\t0\n")
	if bad := better.Regressions(base, false); len(bad) != 0 {
		t.Errorf("better: %v", bad)
	}
	if imp := better.Improvements(base); len(imp) != 3 {
		t.Errorf("improvements: %v", imp)
	}
}

func TestTieOrderModels(t *testing.T) {
	if got := tieOrderOfModels([]string{"Std.stringsContains", "Std.sortSlice"}); len(got) != 1 || got[0] != tieOrderPlaceholder {
		t.Errorf("sort.Slice: %v", got)
	}
	for _, m := range []string{"Std.sortSliceStable", "Std.slicesSortStableFunc", "Std.sortInts", "Std.slicesSort"} {
		if got := tieOrderOfModels([]string{m}); got != nil {
			t.Errorf("%s: %v", m, got)
		}
	}
	if exactPlaceholder(tieOrderPlaceholder) {
		t.Error("the tie order must not be an exact placeholder")
	}
}
