package translate

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestStdNames translates the packages of the module in testdata/stdnames,
// which have the names of packages of the standard library, and functions,
// methods and types with the names of theirs (issue #841). The model calls
// the local ones. Package flag is an error: setter writes its variable. So is
// package flagparse: the method Parse of a flag set is not flag.Parse. Run
// with -update to write the expected files.
func TestStdNames(t *testing.T) {
	for _, pkg := range []string{"errors", "alias", "fmt", "strings", "time", "flag", "funcvalue", "flagparse"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "stdnames", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestStdNameUnknownPath: a package whose import path is not known does not
// get the path of the standard library from its name (issue #841).
func TestStdNameUnknownPath(t *testing.T) {
	res, err := Sources(map[string][]byte{"input.go": []byte(`package time

type Duration int64

func (d Duration) Seconds() int { return 3 }

func F() int { return Duration(0).Seconds() }
`)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(res.Gen, "Std.durationSeconds") || !strings.Contains(res.Gen, "← Duration.Seconds") {
		t.Errorf("the type Duration of a local package time is time.Duration:\n%s", res.Gen)
	}
}
