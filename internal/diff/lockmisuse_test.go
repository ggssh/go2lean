package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestLockMisuse runs the differential test on testdata/lockmisuse: each call
// that ends the process or never returns runs in a child process. A misuse of
// a mutex that the translator does not find is a fatal error in Go and a
// return in the model (docs/trust.md, "Output, exit, input and mutexes"); an
// exit gives the same status in both.
func TestLockMisuse(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "lockmisuse"), Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]bool{}
	for _, m := range rep.Mismatches {
		name, _, _ := strings.Cut(m.Call, "(")
		if m.Go != "fatal" {
			t.Errorf("%s: Go %s, Lean %s: want a fatal error in Go", m.Call, m.Go, m.Lean)
		}
		found[name] = true
	}
	for _, name := range []string{"Release", "Twice"} {
		if !found[name] {
			t.Errorf("no difference for %s: the differential test does not see the fatal error", name)
		}
	}
	if found["Exit"] {
		t.Errorf("a difference for Exit: the status of the process is not the code of the model")
	}
}
