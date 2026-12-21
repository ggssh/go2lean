package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestOwnedArrayReturns(t *testing.T) {
	t.Parallel()
	const cases = 12
	r, err := Run(filepath.Join("testdata", "ownedarrays"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 8*cases || len(r.Mismatches)+len(r.Failed)+len(r.Skipped) != 0 {
		t.Fatalf("expected all owned array and decimal calls to agree: %+v", r)
	}
	for _, c := range r.Unknown {
		// The harness flags fmtSprintf's fallback even when the format and
		// arguments select its exact decimal branch.
		if !(strings.HasPrefix(c.Call, "Version.String(") || strings.HasPrefix(c.Call, "Decimal(")) || c.Go != c.Lean {
			t.Errorf("unexpected unknown or differing result: %+v", c)
		}
	}
}
