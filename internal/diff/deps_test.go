package diff

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// lockTestPkg sets testPkg and testDeps for a test.
func lockTestPkg(t *testing.T, pkg *types.Package, deps map[string]string) {
	t.Helper()
	testPkgMu.Lock()
	p, d, i := testPkg, testDeps, testImports
	testPkg, testDeps, testImports = pkg, deps, nil
	t.Cleanup(func() {
		testPkg, testDeps, testImports = p, d, i
		testPkgMu.Unlock()
	})
}

// TestGoDepImports checks the names of the packages in the Go test: those of
// its own imports, and an alias for each other package, whose name can be
// taken in the test. A package that the test does not name is not imported:
// Go rejects it.
func TestGoDepImports(t *testing.T) {
	lockTestPkg(t, types.NewPackage("example.com/p", "p"), nil)
	named := func(path, name string) types.Type {
		pkg := types.NewPackage(path, name)
		if path == testPkg.Path() {
			pkg = testPkg
		}
		return types.NewNamed(types.NewTypeName(token.NoPos, pkg, "K", nil), types.Typ[types.Int], nil)
	}
	body := ""
	for _, c := range []struct{ path, name, want string }{
		{"example.com/p", "p", "K"},
		{"time", "time", "time.K"},
		{"example.com/a/kind", "kind", "go2leanDep0.K"},
		{"example.com/b/kind", "kind", "go2leanDep1.K"},
		{"example.com/time", "time", "go2leanDep2.K"},
		{"example.com/len", "len", "go2leanDep3.K"},
		{"example.com/a/kind", "kind", "go2leanDep0.K"},
	} {
		got := types.TypeString(named(c.path, c.name), qualifier)
		if got != c.want {
			t.Errorf("%s: %s, want %s", c.path, got, c.want)
		}
		if c.name != "len" {
			body += got + "\n"
		}
	}
	want := "import go2leanDep0 \"example.com/a/kind\"\nimport go2leanDep1 \"example.com/b/kind\"\nimport go2leanDep2 \"example.com/time\"\n\n"
	if got := goDepImports(body); got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}

// importMap imports the packages of a test.
type importMap map[string]*types.Package

func (m importMap) Import(path string) (*types.Package, error) { return m[path], nil }

// TestLiteralFiles checks a literal of refute in a package whose files import
// two packages of one name: the names are those of the file of the function,
// or else of a file in which the literal has the type of the parameter, and
// the error is about the literal, not about the import.
func TestLiteralFiles(t *testing.T) {
	fset := token.NewFileSet()
	m := importMap{}
	check := func(path string, srcs ...string) *types.Package {
		var files []*ast.File
		for _, src := range srcs {
			f, err := parser.ParseFile(fset, path+".go", src, 0)
			if err != nil {
				t.Fatal(err)
			}
			files = append(files, f)
		}
		pkg, err := (&types.Config{Importer: m}).Check(path, fset, files, nil)
		if err != nil {
			t.Fatal(err)
		}
		m[path] = pkg
		return pkg
	}
	check("a/kind", "package kind\ntype K int\ntype S struct{ N int }\nconst Two K = 2\nconst U = 2")
	check("b/kind", "package kind\ntype K int\ntype S struct{ N, M int }\nconst Two K = 3\nconst U = 3")
	pkg := check("p", "package p\nimport \"a/kind\"\nfunc FA(k kind.K, s kind.S) {}",
		"package p\nimport \"b/kind\"\nfunc FB(k kind.K, s kind.S) {}",
		"package p\nimport ak \"a/kind\"\nfunc FC(k ak.K, s ak.S, n int) {}")
	lockTestPkg(t, pkg, map[string]string{"a/kind": "a.kind", "b/kind": "b.kind"})
	for _, c := range []struct {
		fn         string
		param      int
		lit        string
		want, fail string
	}{
		{"FA", 0, "kind.Two", "(2 : Int64)", ""},
		{"FB", 0, "kind.Two", "(3 : Int64)", ""},
		{"FA", 0, "kind.U", "(2 : Int64)", ""},
		{"FB", 0, "kind.U", "(3 : Int64)", ""},
		{"FB", 1, "kind.S{M: 4}", "({ N := (0 : Int64), M := (4 : Int64) } : _root_.b.kind.S)", ""},
		{"FC", 0, "ak.Two", "(2 : Int64)", ""},
		{"FC", 0, "kind.K(5)", "(5 : Int64)", ""},
		{"FC", 2, "7", "(7 : Int64)", ""},
		{"FA", 1, "kind.S{M: 4}", "", "unknown field M in struct literal"},
		{"FA", 1, "kind.S{Q: 1}", "", "unknown field Q in struct literal"},
		{"FC", 1, "kind.S{Q: 1}", "", "unknown field Q in struct literal"},
		{"FA", 0, "nope.K(1)", "", "undefined: nope"},
	} {
		fn := pkg.Scope().Lookup(c.fn)
		p := fn.Type().(*types.Signature).Params().At(c.param)
		v, err := (&litConv{at: fn.Pos()}).read(pkg, c.lit, p.Type())
		if c.fail != "" {
			if err == nil || !strings.Contains(err.Error(), c.fail) {
				t.Errorf("%s %s: error %v, want %q", c.fn, c.lit, err, c.fail)
			}
			continue
		}
		if err != nil || v.leanLit != c.want {
			t.Errorf("%s %s = %s, %v, want %s", c.fn, c.lit, v.leanLit, err, c.want)
		}
	}
}

// TestLeanNames checks which types the Lean side can print: not a struct of a
// package of the program that the package under test does not import, nor an
// instance of a generic struct of another package. A struct of the standard
// library is one that the Lean library prints.
func TestLeanNames(t *testing.T) {
	m := importMap{}
	check := func(path, src string) *types.Package {
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, path+".go", src, 0)
		if err != nil {
			t.Fatal(err)
		}
		pkg, err := (&types.Config{Importer: m}).Check(path, fset, []*ast.File{f}, nil)
		if err != nil {
			t.Fatal(err)
		}
		m[path] = pkg
		return pkg
	}
	check("example.com/far", "package far\ntype S struct{ N int }")
	check("example.com/dep", "package dep\nimport \"example.com/far\"\ntype S struct{ N int }\ntype Far struct{ S far.S }\ntype G[T any] struct{ V T }")
	check("bytes", "package bytes\ntype Buffer struct{ buf []byte }")
	pkg := check("example.com/p", `package p

import (
	"bytes"

	"example.com/dep"
)

type Err struct{ F dep.Far }

func (Err) Error() string { return "" }

type Own[T any] struct{ V T }

var (
	Yes1  int
	Yes2  dep.S
	Yes3  struct{ B bytes.Buffer }
	Yes4  *bytes.Buffer
	Yes5  Err
	Yes6  []bytes.Buffer
	Yes7  map[string][2]dep.S
	No1   dep.Far
	No2   []dep.Far
	No3   [2]dep.Far
	No4   map[string]dep.Far
	No5   struct{ F []dep.Far }
	No6   dep.G[int]
	No7   []dep.G[int]
)
`)
	lockTestPkg(t, pkg, map[string]string{"example.com/dep": "dep"})
	n := 0
	for _, name := range pkg.Scope().Names() {
		v, ok := pkg.Scope().Lookup(name).(*types.Var)
		if !ok {
			continue
		}
		n++
		if got, want := leanNames(v.Type()), strings.HasPrefix(name, "Yes"); got != want {
			t.Errorf("leanNames(%s %s) = %v, want %v", name, v.Type(), got, want)
		}
	}
	if n != 14 {
		t.Errorf("%d variables, want 14", n)
	}
	// An any that holds a type with no instance prints a text that Go cannot
	// give, so that the file builds and no value agrees by accident.
	far, own := pkg.Scope().Lookup("No1").Type(), pkg.Scope().Lookup("Yes2").Type()
	got := leanShowAny([]translate.AnyCase{{Ctor: "far", Type: far}, {Ctor: "own", Type: own}})
	for _, w := range []string{"| .far _ => \"«no instance»\"", "| .own v => goShow v"} {
		if !strings.Contains(got, w) {
			t.Errorf("no %q in:\n%s", w, got)
		}
	}
}

// TestGoHoldsNames checks that a //diff:holds function names a type of another
// package by the alias of its import.
func TestGoHoldsNames(t *testing.T) {
	lockTestPkg(t, types.NewPackage("example.com/p", "p"), nil)
	k := types.NewNamed(types.NewTypeName(token.NoPos, types.NewPackage("example.com/kind", "kind"), "K", nil), types.Typ[types.Int], nil)
	v := func(name string) *types.Tuple { return types.NewTuple(types.NewVar(token.NoPos, testPkg, name, k)) }
	got := goHolds(types.NewSignatureType(nil, nil, nil, v("k"), v(""), false), []string{"r0 == k"})
	if want := "func(k go2leanDep0.K, r0 go2leanDep0.K) {"; !strings.Contains(got, want) {
		t.Errorf("no %q in:\n%s", want, got)
	}
}

// TestAnyBuffer runs packages with a struct that has a field of the standard
// library: the Lean library prints the field, also in a package with any.
func TestAnyBuffer(t *testing.T) {
	t.Parallel()
	const cases = 8
	lean := needLean(t)
	r, err := Run(filepath.Join("testdata", "anybuf"), Options{LeanDir: lean, Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 2*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 {
		t.Errorf("anybuf: expected all calls to agree: %+v", r)
	}
	// Go prints the fields of the buffer in the result of Mk, and the model
	// does not, so only H agrees.
	r, err = Run(filepath.Join("testdata", "anybuf2"), Options{LeanDir: lean, Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 2*cases || len(r.Mismatches) != cases || len(r.Failed)+len(r.Unknown) != 0 {
		t.Errorf("anybuf2: expected only the calls of Mk to differ: %+v", r)
	}
}
