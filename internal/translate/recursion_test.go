package translate

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestRecursionAcrossPackages translates testdata/recursionpkg/app, whose
// //lean:may_panic function calls a function of package lib that reaches a
// recursive function (issue #797).
func TestRecursionAcrossPackages(t *testing.T) {
	for _, name := range []string{"app", "deep"} {
		dir := filepath.Join("testdata", "recursionpkg", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}

// A missing //lean:decreases does not leave a name without a value: in the
// report of go2lean needs, the cause of the name is the statement that does
// not translate (issue #797).
func TestRecursionNeedsCause(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.com/needscause\n\ngo 1.24\n",
		"p.go": `package needscause

func Walk(x any, n int) int {
	m, ok := x.([]any)
	if !ok {
		return 0
	}
	return Walk(m[0], n-1)
}
`} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	res, err := NeedsPackage(dir, Options{})
	if err != nil {
		t.Fatal(err)
	}
	measures, names := 0, 0
	for _, e := range res.Errors {
		if e.Msg == noMeasure {
			measures++
		}
		if e.Cause != nil {
			names++
			if e.Cause.Kind != Unsupported {
				t.Errorf("the cause of %v is %v", e, e.Cause)
			}
		}
	}
	if measures != 1 || names == 0 {
		t.Errorf("%d missing measures and %d names with a cause, want 1 and some: %v", measures, names, res.Errors)
	}
}
