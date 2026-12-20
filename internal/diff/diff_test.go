package diff

import (
	"os/exec"
	"path/filepath"
	"testing"
)

func needLean(t *testing.T) string {
	t.Helper()
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	return filepath.Join("..", "..", "lean")
}

// TestExamples runs the differential test on the examples. They must agree.
func TestExamples(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	for _, ex := range []string{"abs", "numbers", "features", "binsearch", "sort", "semantics", "shapes", "parse", "wordcount", "text", "textmore", "textbytes", "port", "httpget", "probe", "errs", "collections", "stdcalls", "../std/utf8", "../std/unicode", "../std/bits", "funcs", "strfuncs", "lang", "iosync", "state", "floats", "clock", "syncs", "urls", "regexps", "scanners", "osfiles", "readers", "timefuncs", "borrow", "moves", "aliases", "summaries", "appends", "funcfields", "funcnil", "progress", "statuses", "replacer", "stack"} {
		t.Run(ex, func(t *testing.T) {
			t.Parallel()
			rep, err := Run(filepath.Join("..", "..", "examples", ex), Options{LeanDir: lean, Cases: 30, Seed: 1})
			if err != nil {
				t.Fatalf("%s: %v", ex, err)
			}
			if rep.Calls == 0 {
				t.Errorf("%s: no calls", ex)
			}
			for _, m := range rep.Mismatches {
				t.Errorf("%s: %s: Go %s, Lean %s", ex, m.Call, m.Go, m.Lean)
			}
		})
	}
}

// TestFindsDefect is the exit test of issue #4: a translator that translates
// < as ≤ must give different results.
func TestFindsDefect(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("..", "..", "examples", "features"),
		Options{LeanDir: lean, Cases: 30, Seed: 1, Defect: "lt-as-le"})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Mismatches) == 0 {
		t.Fatal("the differential test did not find the defect")
	}
	t.Logf("found the defect: %s: Go %s, Lean %s", rep.Mismatches[0].Call, rep.Mismatches[0].Go, rep.Mismatches[0].Lean)
}
