package translate

import (
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestFmtCross translates the packages of testdata/fmtcross, which give
// values to package a, which prints them (issue #667): a value whose
// String or Error is not pure is rejected where it crosses into a, whose fmt
// guard does not see its type. Run with -update to write the expected files.
func TestFmtCross(t *testing.T) {
	for _, pkg := range []string{"show", "more", "ok", "localtype", "tupdep", "localfield", "embed", "localdepold", "localdepbool", "anon", "anoncross",
		"unexp", "unexperr"} {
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

// TestOpensTypeTuple checks the type of a call with several results, the
// argument of f(g()) (issue #808).
func TestOpensTypeTuple(t *testing.T) {
	tuple := func(tys ...types.Type) *types.Tuple {
		var vars []*types.Var
		for _, ty := range tys {
			vars = append(vars, types.NewVar(0, nil, "", ty))
		}
		return types.NewTuple(vars...)
	}
	num, err := types.Typ[types.Int], types.Universe.Lookup("error").Type()
	for _, c := range []struct {
		ty   *types.Tuple
		want bool
	}{
		{tuple(num, num), false},
		{tuple(err, num), true},
		{tuple(num, types.NewSlice(err)), true},
	} {
		if got := opensType(c.ty, map[types.Type]bool{}); got != c.want {
			t.Errorf("opensType(%s) = %v, want %v", c.ty, got, c.want)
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
	if got := dt.findLocalTypes(); len(got) != 1 || !got[0].unknown || got[0].hook == "" || got[0].holder == nil {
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
		m := tr.depModelOfPkg(p, token.NoPos)
		if m.err == nil || len(m.localTypes) != 1 || !m.localTypes[0].unknown || m.localTypes[0].hook == "" {
			t.Errorf("%s: err = %v, localTypes = %v, want an error and one unknown type", name, m.err, m.localTypes)
		}
	}
}
