package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDepGeneric translates a package that uses instances of a generic
// struct of another package (issue #146). Run with -update to write the
// expected file.
func TestDepGeneric(t *testing.T) {
	dir := filepath.Join("testdata", "depgeneric", "usegens")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// The methods of the generic types of another package give their writes to the
// caller too (issue #955).
func TestDepGenericWrite(t *testing.T) {
	dir := filepath.Join("testdata", "genericwrite", "use")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
