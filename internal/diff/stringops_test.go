package diff

import (
	"path/filepath"
	"testing"
)

func TestStringOperations(t *testing.T) {
	t.Parallel()
	const cases = 30
	rep, err := Run(filepath.Join("testdata", "stringops"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 3*cases || len(rep.Skipped) != 0 || len(rep.Unknown) != 0 || len(rep.Failed) != 0 {
		t.Fatalf("%d calls, skipped %v, unknown %v, failed %v", rep.Calls, rep.Skipped, rep.Unknown, rep.Failed)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	for _, name := range []string{"stringsSplitN", "stringsReplace", "stringsReplaceAll", "stringsCount",
		"stringsTrim", "stringsTrimLeft", "stringsTrimRight", "stringsFields", "stringsRepeat",
		"stringsToValidUTF8", "bytesToValidUTF8"} {
		if c := rep.Coverage["Std."+name]; c == nil || c.Compared != cases {
			t.Errorf("%s: expected %d comparisons, got %+v", name, cases, c)
		}
	}
}
