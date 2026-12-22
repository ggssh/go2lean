package translate

import (
	"go/types"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestFmtCross translates the packages of testdata/fmtcross, which give
// values to package a, which prints them (issue #667): a value whose
// String or Error is not pure is rejected where it crosses into a, whose fmt
// guard does not see its type. Run with -update to write the expected files.
func TestFmtCross(t *testing.T) {
	for _, pkg := range []string{"show", "more", "ok", "localtype", "tupdep", "localfield", "embed", "localdepold", "localdepbool"} {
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

// TestFindLocalHooksPanic checks that a panic of findLocalHooks gives a hook
// that can implement any interface, not an empty list (issue #816).
func TestFindLocalHooksPanic(t *testing.T) {
	dt := &translator{pkg: types.NewPackage("example.com/p", "p")} // no info: it panics
	if got := dt.findLocalHooks(); len(got) != 1 || !got[0].unknown || got[0].hook == "" {
		t.Errorf("findLocalHooks() = %v, want one unknown hook", got)
	}
}
