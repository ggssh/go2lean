package diff

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// TestOpaqueExamples checks the properties of the Go results even when
// run-diff cannot compare the values. Coverage counts calls of a function
// that uses a model, including uses in branches that the call may not take;
// such a call did not reach the opaque value, so it is compared (issue #660).
func TestOpaqueExamples(t *testing.T) {
	const cases = 30
	for _, ex := range []struct {
		name      string
		functions int
		opaque    []string
		exact     []string
		skipped   []string
		// branches are the functions with a branch that returns before the
		// opaque model, and partial the models that only they reach: a
		// call that takes that branch is compared.
		branches, partial []string
	}{
		{name: "floatstr", functions: 4, opaque: []string{"strconvParseFloat", "strconvFormatFloat"}},
		{name: "timeparse", functions: 4, opaque: []string{"timeParse", "timeParseDuration"}},
		{
			name: "mathfuncs", functions: 15,
			opaque: []string{
				"mathPow", "mathLog10", "mathLog2", "mathExp", "mathLog", "mathCos", "mathSin",
				"mathCbrt", "mathHypot", "mathAtan2", "mathTan", "mathAsin", "mathAcos", "mathAtan",
				"mathSinh", "mathCosh", "mathTanh", "mathExp2", "mathExpm1", "mathLog1p", "mathErf",
				"mathErfc", "mathGamma", "mathSincos", "mathLgamma", "mathAsinh", "mathAcosh",
				"mathAtanh", "mathErfinv", "mathErfcinv", "mathJ0", "mathJ1", "mathJn", "mathY0",
				"mathY1", "mathYn",
			},
			exact:    []string{"mathPow10", "mathRoundToEven", "mathNextafter32"},
			skipped:  []string{"Special"}, // []float64, exercised via SpecialCount
			branches: []string{"Decibels", "Bits"},
			partial:  []string{"mathLog10", "mathLog2"},
		},
	} {
		t.Run(ex.name, func(t *testing.T) {
			t.Parallel()
			dir := filepath.Join("..", "..", "examples", ex.name)
			r, err := Run(dir, Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
			if err != nil {
				t.Fatal(err)
			}
			if r.Calls != ex.functions*cases || !slices.Equal(r.Skipped, ex.skipped) {
				t.Fatalf("%d calls, skipped %v", r.Calls, r.Skipped)
			}
			for _, m := range r.Mismatches {
				t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
			}
			for _, m := range r.Failed {
				t.Errorf("%s: Go %s failed %s", m.Call, m.Go, m.Lean)
			}
			// A panic bypasses //diff:holds, and a placeholder can hide it
			// from the mismatch list. No function here is allowed to panic.
			holds := readHolds(dir)
			// Every opaque function here has a property. The two exact
			// functions in mathfuncs are checked by direct comparison.
			byFn := map[string]int{}
			for _, u := range r.Unknown {
				fn, _, _ := strings.Cut(u.Call, "(")
				byFn[fn]++
			}
			for fn := range holds {
				if slices.Contains(ex.branches, fn) {
					if byFn[fn] == 0 || byFn[fn] > cases {
						t.Errorf("%s: %d unknown calls, want 1 to %d", fn, byFn[fn], cases)
					}
				} else if byFn[fn] != cases {
					t.Errorf("%s: %d unknown calls, want %d", fn, byFn[fn], cases)
				}
			}
			for _, u := range r.Unknown {
				if u.Go == "panic" || u.Lean == "panic" {
					t.Errorf("%s: Go %s, Lean %s", u.Call, u.Go, u.Lean)
				}
				fn, _, _ := strings.Cut(u.Call, "(")
				if len(holds[fn]) == 0 {
					t.Fatalf("%s: unknown result without a //diff:holds check", fn)
				}
			}
			for _, name := range ex.opaque {
				c := r.Coverage["Std."+name]
				if slices.Contains(ex.partial, name) {
					if c == nil || c.Unknown == 0 || c.Unknown+c.Compared != c.Reached || c.Differed != 0 {
						t.Errorf("%s: want model unknown on the calls that reach it, got %+v", name, c)
					}
					continue
				}
				if c == nil || c.Reached < cases || c.Unknown != c.Reached || c.Compared != 0 {
					t.Errorf("%s: want model unknown on every call, got %+v", name, c)
				}
			}
			for _, name := range ex.exact {
				c := r.Coverage["Std."+name]
				if c == nil || c.Compared != cases || c.Reached != cases {
					t.Errorf("%s: want %d comparisons, got %+v", name, cases, c)
				}
			}
		})
	}
}
