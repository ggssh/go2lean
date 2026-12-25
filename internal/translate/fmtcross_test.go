package translate

import (
	"errors"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestFmtCross translates the packages of testdata/fmtcross, which give
// values to package a, which prints them (issue #667): a value whose
// String or Error is not pure is rejected where it crosses into a, whose fmt
// guard does not see its type. The String and Error methods of package
// typs and iface are judged in the translation of their own package
// (issue #731): depok gives a pure one to a, and depbad the ones that are
// not pure; deplocal prints them itself, so each reason is the one of the
// method. iface.Code is pure for its own package only. Run with -update to
// write the expected files.
// It sees the errors of the guard also where the callee has no model: see
// TestFmtNoModel.
func TestFmtCross(t *testing.T) {
	allCrossErrors = true
	defer func() { allCrossErrors = false }()
	for _, pkg := range []string{"show", "more", "ok", "localtype", "tupdep", "depok", "depbad", "wrapdep", "deplocal", "localiface", "localfield", "embed", "localdepold", "localdepbool", "anon", "anoncross",
		"reachclosed", "reachnamed", "reachembed", "reachlocal", "reachunwrap", "reachdep", "reachok",
		"unexp", "unexperr", "bodyonly", "bodysees", "ifacefield", "crossfield",
		"generr", "generrok", "generrfmt", "callmodelerr", "crosserr", "crossquiet",
		"ptrarg", "ptrargok", "errinside", "errinsideown", "errhidden", "errinsideok", "errbroken", "twoifaces",
		"held", "signature", "signatureok", "errhook", "errwrapok", "crossinside", "crossinsideok",
		"crossinsideptr", "crossinsidetwo", "crossinsidego", "errstatic", "errstaticelem", "errstaticptr", "errstaticdeep", "errstaticok",
		"handout", "handoutok", "trustwrite", "truststate", "trustonly", "trustdeep", "trustdefer", "trustdyn", "trustcarry",
		"trustkeep", "trustkeepok", "trustinput", "trusterr", "trusterrembed", "trustleak", "trustgive", "trustunmade", "trustmade", "trustassert", "trustfill", "trustfillnew", "trustexit", "trustreflval", "trustfillimp", "trustmadetwo",
		"srcvalue", "srcfunc", "srcgen", "srcgenok", "srcvar", "srcvarerr", "srcvarext", "srcmutas", "srcmutstar", "srcmutaddr", "srcmutgeneric", "srcmutconv", "srcmutrange", "srcmutdep", "srcmutdepres", "srcpanic", "srcbroken", "srcunexp", "srcany", "lastok", "lastbad", "lastvar", "lastvardep", "lastset", "lastalias", "chanok", "chanbad", "chanloop",
		"recvrange", "embval", "embrecv", "embok", "embcross", "crosswrap", "stdvarinit", "stdvarlit", "stdvarrange", "stdvaraddr", "stdvaratoi", "stdvartrust", "stdvardep", "stdfieldwrite", "stdhides", "unchecked", "panicassert", "paniccmp", "panicswitch", "panicbase", "varshared", "varexttab",
		"joincall", "joinprint", "joinmk", "joincopy", "joinhelper", "joindep", "joinwrapf", "joinok", "reflectset", "reflectaddr", "unsafeadd", "unsafewords", "stdvarindex", "stdvarstar",
		"unwrapgen", "unwrapres", "unwrapdep", "unwrapcons", "unwrapok", "reflectconv", "reflectread", "reflectiface", "reflectdep", "reflectzero", "convptr", "convfrom", "convcons", "unsafestring", "unsafemaps", "unsafeslice"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "fmtcross", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestFmtNoModel checks that a call with no model gives one error, not those of
// the values that it gets, and that the error of a print names the expression
// with values that go2lean does not know (issue #1048).
func TestFmtNoModel(t *testing.T) {
	dir := filepath.Join("testdata", "fmtcross", "origin")
	res, err := Dir(dir, Options{})
	var gen string
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// TestFmtExt translates the packages of testdata/fmtext, which print or call
// errors of another module (issue #930).
func TestFmtExt(t *testing.T) {
	for _, pkg := range []string{"a", "recvassign", "recvcall", "embptr", "embptrlit", "textptr", "textmap", "textrange", "textinner", "textaddr", "textcmp", "textcap", "textemb", "textok", "unwrapext", "fillimp"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "fmtext", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestCleanStd checks that each function of cleanStd is one of the standard
// library, takes only basic types and slices of them, and gives an error.
func TestCleanStd(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	for name := range cleanStd {
		i := strings.LastIndex(name, ".")
		pkg, err := imp.Import(name[:i])
		if err != nil {
			t.Fatal(err)
		}
		fn, ok := pkg.Scope().Lookup(name[i+1:]).(*types.Func)
		if !ok {
			t.Errorf("%s is not a function", name)
			continue
		}
		sig := fn.Type().(*types.Signature)
		for j := 0; j < sig.Params().Len(); j++ {
			if ty := sig.Params().At(j).Type(); !plainBoundVar(ty) {
				t.Errorf("%s takes a %s", name, ty)
			}
		}
		if n := sig.Results().Len(); n == 0 || !isError(sig.Results().At(n-1).Type()) {
			t.Errorf("%s gives no error", name)
		}
	}
}

// TestCleanStdPackages checks that cleanStdPackages has each package that a
// function of cleanStd can use and that has an exported variable with an
// interface or a function in it.
func TestCleanStdPackages(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	seen := map[string]bool{}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		if seen[p.Path()] {
			return
		}
		seen[p.Path()] = true
		for _, name := range p.Scope().Names() {
			v, ok := p.Scope().Lookup(name).(*types.Var)
			if ok && v.Exported() && opensType(v.Type(), map[types.Type]bool{}) && !cleanStdPackages[p.Path()] && !strings.Contains(p.Path(), "internal") && !strings.HasPrefix(p.Path(), "vendor/") {
				t.Errorf("cleanStdPackages does not have %s, which has %s", p.Path(), name)
			}
		}
		for _, q := range p.Imports() {
			visit(q)
		}
	}
	for name := range cleanStd {
		p, err := imp.Import(name[:strings.LastIndex(name, ".")])
		if err != nil {
			t.Fatal(err)
		}
		visit(p)
	}
}

// TestFmtImpurity checks that a method that its package does not decide is not
// pure (issue #731), and that the source decides, also if the package has no
// model (issue #930).
func TestFmtImpurity(t *testing.T) {
	pkg := types.NewPackage("example.com/p", "p")
	n := types.NewNamed(types.NewTypeName(0, pkg, "T", nil), types.Typ[types.Int], nil)
	res := types.NewTuple(types.NewVar(0, pkg, "", types.Typ[types.String]))
	fn := types.NewFunc(0, pkg, "String", types.NewSignatureType(types.NewVar(0, pkg, "x", n), nil, nil, nil, res, false))
	for _, c := range []struct {
		name string
		m    depModel
		want string
	}{
		{"pure", depModel{impure: map[string]string{"T.String": ""}}, ""},
		{"not pure", depModel{impure: map[string]string{"T.String": "it writes"}}, "it writes"},
		{"not decided", depModel{impure: map[string]string{"U.String": ""}}, "package example.com/p does not say if it is pure"},
		{"not read", depModel{err: errors.New("no\nmore")}, "package example.com/p does not say if it is pure (no)"},
		{"no model", depModel{err: errors.New("no"), impure: map[string]string{"T.String": ""}}, ""},
		{"other module", depModel{err: errOtherModule}, "package example.com/p does not say if it is pure"},
	} {
		if got := c.m.fmtImpurity(fn); got != c.want {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
		if got := c.m.panicOf(fn); got == "" {
			t.Errorf("%s: a method that no package decides can panic", c.name)
		}
	}
}

// TestTextImpurity checks that a pure method of another module that its package
// does not decide can change its text (issue #930).
func TestTextImpurity(t *testing.T) {
	pkg := types.NewPackage("example.com/p", "p")
	n := types.NewNamed(types.NewTypeName(0, pkg, "T", nil), types.Typ[types.Int], nil)
	res := types.NewTuple(types.NewVar(0, pkg, "", types.Typ[types.String]))
	fn := types.NewFunc(0, pkg, "String", types.NewSignatureType(types.NewVar(0, pkg, "x", n), nil, nil, nil, res, false))
	for _, c := range []struct {
		varies map[string]string
		want   string
	}{
		{map[string]string{"T.String": ""}, ""},
		{map[string]string{"T.String": "it varies"}, "it varies"},
		{nil, "does not say if it is constant"},
	} {
		m := &depModel{err: errOtherModule, impure: map[string]string{"T.String": ""}, varies: c.varies}
		tr := &translator{pkg: types.NewPackage("example.com/q", "q"), opts: Options{depModels: map[string]*depModel{pkg.Path(): m}}}
		if got := tr.textImpurity(n, fn); (got == "") != (c.want == "") || !strings.Contains(got, c.want) {
			t.Errorf("varies = %v: got %q, want %q", c.varies, got, c.want)
		}
	}
}

// TestReflectWrite checks that a function or a method of package reflect that
// reflectReads does not have counts as a write, also one that this Go does not
// have, and so does a method of an interface that a reflect.Value can have.
func TestReflectWrite(t *testing.T) {
	src := `package p

import (
	"iter"
	"reflect"
	"unsafe"
)

type T[E any] interface {
	Set(reflect.Value)
	Convert(E) E
	OfTheNextGo(reflect.Value)
	SetBytes([]byte)
	SetZero()
	UnsafePointer() unsafe.Pointer
	Methods() iter.Seq2[int, int]
}

type F[E any] interface {
	Set(string) error
	SetBytes(string)
	SetZero(E)
	Kind() reflect.Kind
	Other(E)
	Pointer()
}
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := (&types.Config{Importer: importer.ForCompiler(fset, "source", nil)}).Check("p", fset, []*ast.File{f}, nil)
	if err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]bool{"T": true, "F": false} {
		u := pkg.Scope().Lookup(name).Type().Underlying().(*types.Interface)
		for i := 0; i < u.NumMethods(); i++ {
			if m := u.Method(i); reflectIface(m) != want {
				t.Errorf("reflectIface(%s.%s) = %v", name, m.Name(), !want)
			}
		}
	}
	refl := types.NewPackage("reflect", "reflect")
	for _, name := range []string{"Methods", "Convert", "Set", "SetInt", "Addr", "UnsafeAddr", "UnsafePointer", "Pointer", "Call", "CallSlice", "Method", "MethodByName", "Slice", "Slice3",
		"Seq2", "NewAt", "Copy", "Swapper", "MakeFunc", "OfTheNextGo"} {
		if fn := types.NewFunc(0, refl, name, types.NewSignatureType(nil, nil, nil, nil, nil, false)); !reflectWrite(fn) {
			t.Errorf("reflect %s is not a write", name)
		}
	}
}

// TestHasTypeParam checks which interfaces depend on a type parameter (issue
// #871).
func TestHasTypeParam(t *testing.T) {
	src := `package p

type G[T any] struct{ X T }

type R struct{ Next *R }

type F[T any] interface {
	ptr() *T
	slice() []T
	array() [2]T
	key() map[T]int
	val() map[int]T
	ch() chan T
	fun() func(T)
	res() func() T
	param(T)
	str() struct{ X T }
	inst() G[T]
	iface() interface{ Get() T }
	union() interface{ ~[]T | int }
	no() (G[int], *R, []map[string]int, error, func(int) string)
}

func f() {
	type local struct{}
	type L interface{ Get() local }
	var _ L
}
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Defs: map[*ast.Ident]types.Object{}}
	pkg, err := (&types.Config{Importer: importer.Default(), Error: func(error) {}}).Check("p", fset, []*ast.File{f}, info)
	if pkg == nil {
		t.Fatal(err)
	}
	u := pkg.Scope().Lookup("F").Type().Underlying().(*types.Interface)
	for i := 0; i < u.NumMethods(); i++ {
		m := u.Method(i)
		if got, want := hasTypeParam(m.Type(), map[types.Type]bool{}), m.Name() != "no"; got != want {
			t.Errorf("hasTypeParam(%s) = %v, want %v", m.Name(), got, want)
		}
	}
	for id, o := range info.Defs {
		if id.Name == "L" && !hasTypeParam(o.Type().Underlying(), map[types.Type]bool{}) {
			t.Error("a type that is local to a function can depend on its type parameters")
		}
	}
}

// TestUnnamedStructs checks which structs with no name the fmt guard follows
// (issue #819): not the type of a type declaration, whose methods are those
// of its name, and not one with no methods. The method Get of the generic one
// has a type parameter as its result, and an instance of it implements I.
func TestUnnamedStructs(t *testing.T) {
	src := `package p

type I interface{ Get() int }

type J interface{ Other() int }

type B struct{}

func (B) M() {}

type G[T any] struct{ V T }

func (g G[T]) Get() T { return g.V }

type Named struct{ B }

type Alias = struct{ *B }

type Z struct{ F struct{ B; X int } }

var noMethods struct{ X int }

func f[T any]() any {
	type Local struct{ B }
	return func() any { return struct{ G[T] }{} }
}
`
	tr, err := check(map[string][]byte{"p.go": []byte(src)}, Options{Dir: "."})
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, st := range tr.unnamedStructs() {
		got = append(got, types.TypeString(st, tr.qualifier))
	}
	want := []string{"struct{*B}", "struct{B; X int}", "struct{G[T]}"}
	if !slices.Equal(got, want) {
		t.Fatalf("unnamedStructs = %v, want %v", got, want)
	}
	gen := methodType{ty: tr.unnamedStructs()[2]}
	for name, want := range map[string]bool{"I": true, "J": false} {
		iface := tr.pkg.Scope().Lookup(name).Type().Underlying().(*types.Interface)
		if got := gen.implements(iface); got != want {
			t.Errorf("implements(%s) = %v, want %v", name, got, want)
		}
	}
}

// TestFindLocalTypesPanic checks that a panic of findLocalTypes gives a type
// that can implement any interface, not an empty list (issue #816).
func TestFindLocalTypesPanic(t *testing.T) {
	dt := &translator{pkg: types.NewPackage("example.com/p", "p")} // no info: it panics
	if got := dt.findLocalTypes(nil); len(got) != 1 || !got[0].unknown || got[0].hook.name == "" || got[0].goHook.name == "" || got[0].cross.name == "" {
		t.Errorf("findLocalTypes() = %v, want one unknown hook", got)
	}
}

// TestDepModelNoSource checks that the types of a package that go2lean cannot
// find or read are not known, so that each of them can implement any interface
// (issue #816).
func TestDepModelNoSource(t *testing.T) {
	p := types.NewPackage("example.com/p", "p")
	for name, pkgs := range map[string]map[string]listedPackage{
		"no directory": {},
		"not readable": {p.Path(): {Dir: filepath.Join(t.TempDir(), "missing")}},
	} {
		tr := &translator{opts: Options{goPackages: pkgs, depModels: map[string]*depModel{}}}
		m := tr.depModelOfPkg(p)
		if !m.stdErrWrite.inside || !m.stdErrWrite.vars {
			t.Errorf("%s: stdErrWrite = %v, want each write", name, m.stdErrWrite)
		}
		if m.err == nil || len(m.localTypes) != 1 || !m.localTypes[0].unknown || m.localTypes[0].hook.name == "" {
			t.Errorf("%s: err = %v, localTypes = %v, want an error and one unknown type", name, m.err, m.localTypes)
		}
	}
}
