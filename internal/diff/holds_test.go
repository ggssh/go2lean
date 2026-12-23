package diff

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// TestReadHoldsFiles checks that the //diff:holds lines are those of the files
// that Go builds, not of a file for another platform (issue #858).
func TestReadHoldsFiles(t *testing.T) {
	dir := t.TempDir()
	for f, s := range map[string]string{
		"go.mod": "module m\n\ngo 1.24\n",
		"a.go":   "//go:build !foo\n\npackage p\n\n//diff:holds r0 == 1\nfunc F() int { return 1 }\n",
		"b.go":   "//go:build foo\n\npackage p\n\n//diff:holds r0 == 2\nfunc F() int { return 2 }\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, f), []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOFLAGS", "-tags=foo")
	got := readHolds(dir)
	if want := map[string][]string{"F": {"r0 == 2"}}; !maps.EqualFunc(got, want, slices.Equal) {
		t.Errorf("readHolds = %v, want %v", got, want)
	}
}
