package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestResliceAcrossPackages translates testdata/reslicepkg/app, whose
// //lean:may_panic function calls a function of package lib that reaches a
// slice expression up to a bound that can be more than the length (issue
// #407), and one that calls a function of lib that sorts with a less
// function (issue #668). Run with -update to write the expected file.
func TestResliceAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "reslicepkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// TestBufferGrowAcrossPackages translates testdata/buffergrowpkg/app, which
// calls UnreadByte on a buffer that package lib grows (issue #482): Grow takes a fresh tick (GoIO) in lib and app.
func TestBufferGrowAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "buffergrowpkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// TestPackageStateAcrossPackages covers direct and indirect package views,
// as well as callers whose side effects cannot be put in a sequential view.
func TestPackageStateAcrossPackages(t *testing.T) {
	for _, name := range []string{"app", "once", "reject", "startup"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "pkgstatedep", name)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
