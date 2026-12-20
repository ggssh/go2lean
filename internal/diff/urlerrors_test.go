package diff

import (
	"path/filepath"
	"testing"
)

func TestURLErrors(t *testing.T) {
	t.Parallel()
	const cases = 64
	r, err := Run(filepath.Join("testdata", "urlerrors"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls < 3*cases+3 || len(r.Skipped)+len(r.Failed)+len(r.Unknown) != 0 {
		t.Fatalf("expected exact results: %+v", r)
	}
	for _, m := range r.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}

// Check the sum before constructing an oversized path. Repeated elements
// can overflow a signed int even though each input string fits in memory.
func TestURLErrorsJoinPathBound(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const src = `import Go2Lean.Url
open Go2Lean
#guard Url.joinPathBound 3 2 8 == 45
#guard Url.joinPathBound 0 (2^30) (2^30 * 2^33) ≥ 2^63
#guard Url.joinPathBound 0 1 (2^63 / 3 - 3) < 2^63
#guard Url.joinPathBound 0 1 (2^63 / 3 - 2) ≥ 2^63
`
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("URL.JoinPath: %v\n%s", err, out)
	}
}
