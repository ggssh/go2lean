package diff

import (
	"path/filepath"
	"testing"
)

func TestFmtValues(t *testing.T) {
	t.Parallel()
	const cases = 24
	r, err := Run(filepath.Join("testdata", "fmtvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Mismatches)+len(r.Failed)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact formatting: %+v", r)
	}
	// libOpaque conservatively marks even these plain formats unknown
	// because the same functions have an opaque fallback. Compare the
	// actual bytes for every such call without changing that classification.
	for _, u := range r.Unknown {
		if u.Go == "panic" || u.Go != u.Lean {
			t.Errorf("%s: Go %q, Lean %q", u.Call, u.Go, u.Lean)
		}
	}
	for _, name := range []string{"Std.fmtSprint", "Std.fmtSprintf"} {
		if c := r.Coverage[name]; c == nil || c.Compared+c.Unknown != 3*cases {
			t.Errorf("%s: want %d comparisons, got %+v", name, 3*cases, c)
		}
	}
}
