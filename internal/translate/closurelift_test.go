package translate

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// liftSource gives the text of a file after liftClosures, or "" if it lifts
// nothing.
func liftSource(t *testing.T, name string, src []byte) string {
	t.Helper()
	text, same := liftWith(t, name, src, "")
	if !same {
		t.Fatalf("the names changed:\n%s", text)
	}
	return text
}

// liftWith lifts the literals of a file, and tells if sameLifted accepts the
// new file. The new package also has the declarations in extra.
func liftWith(t *testing.T, name string, src []byte, extra string) (string, bool) {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, name, src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
		Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{}, Implicits: map[ast.Node]types.Object{}}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	pkg, err := conf.Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	l := liftClosures(fset, pkg, info, []*ast.File{f}, map[string][]byte{name: src})
	if l == nil {
		return "", true
	}
	files := l.files
	if extra != "" {
		e, err := parser.ParseFile(fset, "extra.go", "package p\n"+extra, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, e)
	}
	liftedInfo := &types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	liftedPkg, err := conf.Check("p", fset, files, liftedInfo)
	if err != nil {
		t.Fatalf("the lifted file does not type-check: %v", err)
	}
	return string(l.srcs[name]), l.sameLifted(fset, liftedPkg, liftedInfo, pkg, info)
}

// sameLifted sees that a name in a body means another thing in the new
// package: here a declaration of the package hides one of Go.
func TestLiftedNames(t *testing.T) {
	t.Parallel()
	const src = `package p

import "strings"

type G[T any] struct{ v T }

func (g *G[T]) set(v T) { g.v = v }

type E struct {
	G[string]
	strings.Builder
	*H
}

type H struct{ next *E }

func use(e E) (s string) {
	e.set("a")
	switch x := any(e.v).(type) {
	case string:
		s = x
	}
	return G[string]{v: s}.v
}

func F(a int) string {
	n, s := 0, ""
	f := func(x int) {
		n = min(x, 3)
		var k uint8 = 200
		if s = "x"; true && k > 100 {
			n++
		}
	}
	f(a)
	return s
}
`
	for _, test := range []struct {
		extra string
		same  bool
	}{
		{"", true},
		{"type T int; func max(a int) int { return a }", true},
		{"func min(a, b int) int { return a }", false},
		{"const true = 1 > 2", false},
		{"type uint8 int", false},
	} {
		if text, same := liftWith(t, "f.go", []byte(src), test.extra); text == "" || same != test.same {
			t.Errorf("with %q in the package: same = %v, want %v\n%s", test.extra, same, test.same, text)
		}
	}
}

// The rewrite of liftClosures is in the trust base, so this test runs each
// program of testdata/liftrun/programs.go and its rewritten text in Go, on the same
// inputs: the results, the panics and the memory of the slice argument are the
// same.
func TestLiftedProgramsRun(t *testing.T) {
	t.Parallel()
	src, err := os.ReadFile(filepath.Join("testdata", "liftrun", "programs.go"))
	if err != nil {
		t.Fatal(err)
	}
	lifted := liftSource(t, "programs.go", src)
	fn := regexp.MustCompile(`(?m)^func (C\d+)\(`)
	made := regexp.MustCompile(`(?m)^func (?:\(.*\) )?(C\d+)_\w+[\[(]`)
	rewritten := map[string]bool{}
	for _, m := range made.FindAllStringSubmatch(lifted, -1) {
		rewritten[m[1]] = true
	}
	var kept []string
	var tables strings.Builder
	for _, pkg := range []string{"p", "q"} {
		fmt.Fprintf(&tables, "var %sFuncs = map[string]fn{\n", pkg)
		for _, m := range fn.FindAllStringSubmatch(string(src), -1) {
			fmt.Fprintf(&tables, "\t%q: %s.%s,\n", m[1], pkg, m[1])
			if pkg == "p" && !rewritten[m[1]] {
				kept = append(kept, m[1])
			}
		}
		tables.WriteString("}\n")
	}
	// Those keep the literal: a hidden name, a literal that is stored, passed
	// or deferred, and so on.
	if want := "C03 C23 C44 C45 C47 C48 C51 C53 C54 C55 C56 C60 C62 C64 C68 C69 C72"; strings.Join(kept, " ") != want {
		t.Errorf("the programs that keep all their literals: %s, want %s", strings.Join(kept, " "), want)
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod":  "module lifted\n\ngo 1.24\n",
		"p/p.go":  string(src),
		"q/q.go":  strings.Replace(lifted, "\npackage p\n", "\npackage q\n", 1),
		"main.go": liftRunMain + tables.String(),
	} {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil || string(out) != "" {
		t.Errorf("the programs differ: %v\n%s", err, out)
	}
}

// liftRunMain prints the calls where a function of p and of q differ.
const liftRunMain = `package main

import (
	"fmt"
	"lifted/p"
	"lifted/q"
)

type fn = func(int, int, []int) (int, []int)

func run(f fn, a, b int, s []int) (out string) {
	s = append(make([]int, 0, len(s)+3), s...)
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprint("panic ", r)
		}
		out += fmt.Sprint(" s=", s, s[:cap(s)])
	}()
	x, y := f(a, b, s)
	return fmt.Sprint(x, y, y == nil)
}

func main() {
	for name, f := range pFuncs {
		for _, a := range []int{0, 1, -3, 4, 7, 19} {
			for _, b := range []int{0, 2, -1, 5} {
				for _, s := range [][]int{nil, {1}, {3, -2}, {5, 1, 4}, {2, 2, 7, -9, 1}} {
					if x, y := run(f, a, b, s), run(qFuncs[name], a, b, s); x != y {
						fmt.Println(name, a, b, s, "\n ", x, "\n ", y)
					}
				}
			}
		}
	}
}

`
