package diff

import (
	"path/filepath"
	"testing"
)

func TestHexValues(t *testing.T) {
	t.Parallel()
	const cases = 36
	r, err := Run(filepath.Join("testdata", "hexvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 8*cases || len(r.Skipped)+len(r.Failed)+len(r.Unknown) != 0 {
		t.Fatalf("expected exact results: %+v", r)
	}
	for _, m := range r.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	for _, name := range []string{"EncodedLen", "DecodedLen", "Encode", "Decode", "EncodeToString", "DecodeString"} {
		if c := r.Coverage["Std.hex"+name]; c == nil || c.Compared < cases {
			t.Errorf("hex.%s: want at least %d comparisons, got %+v", name, cases, c)
		}
	}
}
