package diff

import (
	"path/filepath"
	"testing"
)

// TestReflectMeta compares the translated reflect metadata (#620) with Go:
// every function of the probe is compared, panics included, and each model
// that the translator dispatches is reached.
func TestReflectMeta(t *testing.T) {
	t.Parallel()
	const cases = 20
	r, err := Run(filepath.Join("testdata", "reflectmeta"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Unknown) != 0 {
		t.Fatalf("expected exact results: %+v", r)
	}
	for _, m := range r.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if want := 27 * cases; r.Calls != want {
		t.Errorf("%d calls, want %d (skipped: %v)", r.Calls, want, r.Skipped)
	}
	for _, name := range []string{"ValueOf", "TypeOf", "ValueIsValid", "ValueKind", "ValueType", "TypeKind",
		"TypeElem", "TypeKey", "TypeLen", "TypeName", "TypeString", "TypePkgPath", "KindString"} {
		if c := r.Coverage["Std.reflect"+name]; c == nil || c.Compared < cases {
			t.Errorf("reflect %s: want at least %d comparisons, got %+v", name, cases, c)
		}
	}
}
