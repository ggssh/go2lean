package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestNaNBits(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "nanbits"), Options{LeanDir: needLean(t), Cases: 3, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Skipped) != 0 || r.Calls != 9 {
		t.Fatalf("want exact ordinary bits and unknown NaN payloads, got %+v", r)
	}
	seen := map[string]bool{}
	for _, u := range r.Unknown {
		// Static reachability can mark the whole model unknown even
		// when this input takes the exact branch. Check it directly.
		if strings.HasPrefix(u.Call, "Ordinary") {
			if u.Go != u.Lean {
				t.Fatalf("ordinary bits differed: %+v", u)
			}
			continue
		}
		for _, name := range u.Placeholders {
			seen[name] = true
		}
	}
	if !seen["nanBits64"] || !seen["nanBits32"] {
		t.Fatalf("missing NaN observation: %+v", r.Unknown)
	}
}
