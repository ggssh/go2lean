package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDotlessModule translates the packages of the module myapp, whose path
// has no dot, as std paths do not (issue #658): its package myapp/a, and the
// module mylib that it replaces, are not of the standard library, so the fmt
// guard checks their String, Error, Format and GoString methods. Run with
// -update to write the expected files.
func TestDotlessModule(t *testing.T) {
	for _, pkg := range []string{"run", "uselib", "ok"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "dotlessmodule", "app", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestIsStdPath: the standard library is what go list lists, not a path with
// no dot (issue #658).
func TestIsStdPath(t *testing.T) {
	for path, want := range map[string]bool{
		"fmt": true, "math/big": true, "unsafe": true, "net/http": true,
		"myapp": false, "myapp/a": false, "mylib": false, "golean/prog": false,
		"example.com/x": false, "github.com/acme/lib": false,
	} {
		if got := isStdPath(path); got != want {
			t.Errorf("isStdPath(%q) = %v, want %v", path, got, want)
		}
	}
}
