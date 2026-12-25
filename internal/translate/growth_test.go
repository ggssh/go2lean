package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestGrowthAcrossPackages translates testdata/growsharepkg/app, which calls
// functions of package lib that append to memory with two names (issue #980).
// Run with -update to write the expected file.
func TestGrowthAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "growsharepkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
