package diff

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestOpaqueResults is the test of issue #326: a call that reaches an opaque
// value is reported as "model unknown" and not as a mismatch, the
// //diff:holds properties of its spec hold on Go's results, a call that
// reaches none is compared, and the coverage names the models.
func TestOpaqueResults(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "opaque"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("mismatch: %s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	for _, m := range rep.Failed {
		t.Errorf("property: %s: Go %s: %s", m.Call, m.Go, m.Lean)
	}
	if len(rep.Unknown) == 0 {
		t.Fatal("no call reached an opaque value")
	}
	for _, u := range rep.Unknown {
		if strings.HasPrefix(u.Call, "Plain") {
			t.Errorf("Plain reaches no opaque value: %v", u)
		}
	}
	c := rep.Coverage["Std.mathPow"]
	if c == nil || c.Reached == 0 {
		t.Fatalf("coverage: %+v", rep.Coverage)
	}
	if c.Compared == c.Reached {
		t.Errorf("Std.mathPow: every call compared a result, but its value is opaque: %+v", *c)
	}
	if h := rep.Coverage["Std.stringsContains"]; h == nil || h.Compared != h.Reached || h.Reached == 0 {
		t.Errorf("Std.stringsContains is exact, and every call must compare: %+v", h)
	}
	// The counts are a partition, and the TSV that the corpus runners sum
	// says the same (issue #441): an unknown call is not a compared call.
	for m, cv := range rep.Coverage {
		if cv.Compared+cv.Unknown+cv.Differed != cv.Reached {
			t.Errorf("%s: %+v does not add up", m, *cv)
		}
	}
	var tsv bytes.Buffer
	if err := rep.Table().WriteTSV(&tsv, "test"); err != nil {
		t.Fatal(err)
	}
	back, err := ParseCoverageTSV(&tsv)
	if err != nil || *back["Std.mathPow"] != *c || back["Std.mathPow"].Unknown == 0 {
		t.Errorf("tsv round trip: %v, %+v", err, back["Std.mathPow"])
	}
	var out bytes.Buffer
	rep.Print(&out, "opaque")
	rep.PrintCoverage(&out)
	if !strings.Contains(out.String(), "model unknown") || !strings.Contains(out.String(), "Std.mathPow") {
		t.Errorf("the report does not name the unknown model:\n%s", out.String())
	}
	t.Logf("\n%s", out.String())
	// The baseline names a model that is not compared: it must fail.
	dir := t.TempDir()
	f := filepath.Join(dir, "baseline")
	if err := os.WriteFile(f, []byte("# a model that was covered\nStd.mathPow\nStd.notReached\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	bad, err := rep.CheckBaseline(f)
	if err != nil || len(bad) != 1 || bad[0] != "Std.mathPow" {
		t.Errorf("baseline: %v, %v", bad, err)
	}
}

// TestOpaqueFailedProperty: a //diff:holds property that Go's result does
// not satisfy is a failure.
func TestOpaqueFailedProperty(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "opaquefail"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Failed) == 0 {
		t.Fatal("the property r0 >= 0 holds on every call, so the test did not find the failure")
	}
	t.Logf("%d failed, such as %s", len(rep.Failed), rep.Failed[0].Call)
}

// TestUnstableSortTieOrder: a call that reaches an unstable sort is never an
// exact comparison and never a difference, because Go may order equal keys
// as it likes (issues #521, #441); the stable sort is compared.
func TestUnstableSortTieOrder(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "unstablesort"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("mismatch (a tie order is not a difference): %s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if u := rep.Coverage["Std.sortSlice"]; u == nil || u.Reached == 0 || u.Compared != 0 || u.Differed != 0 {
		t.Errorf("Std.sortSlice: %+v", u)
	}
	if s := rep.Coverage["Std.sortSliceStable"]; s == nil || s.Reached == 0 || s.Compared != s.Reached {
		t.Errorf("Std.sortSliceStable: %+v", s)
	}
	for _, u := range rep.Unknown {
		if strings.HasPrefix(u.Call, "ByParityStable") {
			t.Errorf("the stable sort is compared: %v", u)
		}
	}
}
