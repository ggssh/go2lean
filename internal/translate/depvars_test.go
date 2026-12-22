package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDepVars translates the packages of testdata/depvars (issue #146):
// package use reads the sentinels and the constant variables of package
// lib, which are the constants of the model of lib; package bad reads a
// variable that a function of lib changes and one that package w writes,
// and each is an error with the reason. Run with -update to write the
// expected files.
func TestDepVars(t *testing.T) {
	for _, pkg := range []string{"use", "bad"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "depvars", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
