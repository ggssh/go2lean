package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestDepMethodBorrow translates calls of methods of another package of the
// program: the receiver is the first argument, and a value receiver of a
// method with a pointer receiver is a borrow (issue #85).
func TestDepMethodBorrow(t *testing.T) {
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example.com/dm\n\ngo 1.24\n",
		"a/a.go": `package a

type C struct{ N int }

func (c *C) Inc() { c.N++ }

func (c C) Get() int { return c.N }
`,
		"b/b.go": `package b

import "example.com/dm/a"

type W struct {
	c a.C
	p *a.C
}

func F() int {
	var w W
	w.c.Inc()
	return w.c.Get()
}

func G(w *W) {
	w.p.Inc()
}
`,
	}
	for name, src := range files {
		p := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	res, err := Dir(filepath.Join(dir, "b"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"let r ← _root_.a.C.Inc (some w.c)",
		"w := { w with c := r.getD default }",
		"return (← _root_.a.C.Get w.c)",
		"let r ← _root_.a.C.Inc ((← Ptr.get w_1).p)",
		"w_1 ← Ptr.modify w_1 (fun s0 => pure { s0 with p := r })",
	} {
		if !strings.Contains(res.Gen, want) {
			t.Errorf("the translation has no %q:\n%s", want, res.Gen)
		}
	}
}
