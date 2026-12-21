package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

func TestPointerArrayCopy(t *testing.T) {
	t.Parallel()
	const cases = 16
	r, err := Run(filepath.Join("testdata", "pointerarraycopy"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Unknown)+len(r.Failed) != 0 ||
		!slices.Equal(r.Skipped, []string{"ID.Fill", "Record.Fill"}) {
		t.Fatalf("expected all pointer array copy calls to agree: %+v", r)
	}
}
