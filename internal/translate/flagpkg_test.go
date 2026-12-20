package translate

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestFlagRegistrationAcrossPackages translates the programs of
// testdata/flagpkg, where Go panics with "flag redefined" because a package
// that main imports registers a flag that is registered twice (issue #602):
// the same function called twice, the same name in two imported packages, in
// main and an imported package, and in an init function. The translator
// must not give a main that returns normally. Run with -update to write the
// expected files.
func TestFlagRegistrationAcrossPackages(t *testing.T) {
	for _, app := range []string{"app", "app2", "app3", "app4"} {
		t.Run(app, func(t *testing.T) {
			dir := filepath.Join("testdata", "flagpkg", app)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestFlagRegistrationAcrossPackagesPanics checks the premise of the test
// above with the Go toolchain: each program panics with "flag redefined".
func TestFlagRegistrationAcrossPackagesPanics(t *testing.T) {
	for _, app := range []string{"app", "app2", "app3", "app4"} {
		t.Run(app, func(t *testing.T) {
			cmd := exec.Command("go", "run", "./"+app)
			cmd.Dir = filepath.Join("testdata", "flagpkg")
			out, err := cmd.CombinedOutput()
			if err == nil || !strings.Contains(string(out), "flag redefined: n") {
				t.Fatalf("go run %s: want a panic with \"flag redefined: n\", got err=%v\n%s", app, err, out)
			}
		})
	}
}
