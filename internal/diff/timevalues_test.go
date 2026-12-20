package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestTimeValues(t *testing.T) {
	t.Parallel()
	const cases = 16
	r, err := Run(filepath.Join("testdata", "timevalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 6*cases || len(r.Skipped)+len(r.Failed) != 0 {
		t.Fatalf("unexpected report: %+v", r)
	}
	for _, m := range r.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// The Date and AddDate models have an opaque fallback for extreme
	// dates. These bounded inputs stay in the exact branch.
	clock := 0
	for _, u := range r.Unknown {
		if strings.HasPrefix(u.Call, "ReadClock(") && u.Go != "panic" && u.Lean != "panic" {
			clock++
			continue
		}
		if !strings.HasPrefix(u.Call, "Calendar(") || u.Go == "panic" || u.Go != u.Lean {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	if clock != cases {
		t.Errorf("expected %d opaque clock results, got %d", cases, clock)
	}
	for _, name := range []string{"timeFormat", "monthString", "weekdayString", "durationString", "durationRound", "timeFromUnix", "timeUnixMilli", "timeUnixMicro"} {
		if c := r.Coverage["Std."+name]; c == nil || c.Compared < cases {
			t.Errorf("%s: expected at least %d exact calls, got %+v", name, cases, c)
		}
	}
}
