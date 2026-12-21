package diff

import (
	"path/filepath"
	"testing"
)

func TestConstantWriterText(t *testing.T) {
	t.Parallel()
	const cases = 4
	r, err := Run(filepath.Join("testdata", "writertext"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 {
		t.Fatalf("expected exact text: %+v", r)
	}
	for _, name := range []string{"Std.bufferFprint", "Std.bufferString", "Std.builderFprint", "Std.builderString"} {
		if c := r.Coverage[name]; c == nil || c.Compared != cases || c.Reached != cases {
			t.Errorf("%s: %+v, want all %d compared", name, c, cases)
		}
	}
}
