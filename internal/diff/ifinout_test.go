package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

func TestIfInOutWriteBack(t *testing.T) {
	t.Parallel()
	const cases = 16
	dir := filepath.Join("..", "translate", "testdata", "ifinout")
	rep, err := Run(dir, Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 5*cases || len(rep.Mismatches)+len(rep.Unknown)+len(rep.Failed) != 0 ||
		!slices.Equal(rep.Skipped, []string{"counter.advance"}) {
		t.Fatalf("expected all branch and panic outcomes to agree: %+v", rep)
	}
}

func TestIfInOutShadow(t *testing.T) {
	t.Parallel()
	const cases = 4
	dir := filepath.Join("testdata", "ifinoutshadow")
	rep, err := Run(dir, Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 4*cases || len(rep.Mismatches)+len(rep.Unknown)+len(rep.Failed) != 0 ||
		!slices.Equal(rep.Skipped, []string{"parser.As"}) {
		t.Fatalf("expected the local and standard As calls to agree: %+v", rep)
	}
}
