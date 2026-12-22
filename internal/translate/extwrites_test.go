package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestExtWrites translates the packages of testdata/extwrites, where
// packages w and dot write the package-level variables of package a
// (issue #721). Each variable that another package of the module can write
// is not a constant of the model of a: package b, whose contract would
// hold only if a.Limit were 10, is rejected, and package ok, which uses
// only the variables that no other package writes, translates. Run with
// -update to write the expected files.
func TestExtWrites(t *testing.T) {
	for _, pkg := range []string{"a", "b", "ok"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "extwrites", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
