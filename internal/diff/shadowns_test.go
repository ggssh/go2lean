package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// A parameter with the name of the package's Lean namespace must not hide the
// namespace (issue #265). In p, T has a field Max, as the package variable
// Max, so in a method of T the model names the variable p.Max; the parameter
// p made that the field of the parameter. The case of another package (a
// parameter q and q.G) is in the golden test shadowns: run-diff does not
// take two packages yet (#146).
var shadowFiles = map[string]string{
	"go.mod": "module shadowdiff\n\ngo 1.24\n",
	"p/p.go": `package p

type T struct{ Max int }

var Max = 5

func (t T) G() int { return t.Max + 1 }

func (t T) Get(p T) int { return Max + p.Max*0 }

func (t T) Set(p T) T { t.Max = Max + p.Max; return t }
`,
}

func TestShadowedNamespace(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	for name, src := range shadowFiles {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(filepath.Join(dir, "p"), Options{LeanDir: lean, Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"T.Get", "T.Set", "T.G"} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}
