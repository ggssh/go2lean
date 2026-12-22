package translate

import (
	"go/importer"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// TestPureStdFuncs checks the list of functions of the standard library that
// a pure String or Error method can call (fmtpure.go, issue #769): each
// exists, and takes only strings, numbers, bools and runes, so that it
// cannot write memory of the caller, call a function value or call a method
// of an argument. The functions of pureStdReads take a slice too, which
// they only read.
func TestPureStdFuncs(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	pkgs := map[string]*types.Package{}
	for key := range pureStdFuncs {
		i := strings.LastIndex(key, ".")
		path, name := key[:i], key[i+1:]
		p := pkgs[path]
		if p == nil {
			var err error
			if p, err = imp.Import(path); err != nil {
				t.Fatal(err)
			}
			pkgs[path] = p
		}
		fn, ok := p.Scope().Lookup(name).(*types.Func)
		if !ok {
			t.Errorf("%s is not a function", key)
			continue
		}
		sig := fn.Type().(*types.Signature)
		for i := 0; i < sig.Params().Len(); i++ {
			b, ok := sig.Params().At(i).Type().Underlying().(*types.Basic)
			if ok && b.Kind() != types.UnsafePointer {
				continue
			}
			if !pureStdReads[key] {
				t.Errorf("%s takes %s, which is not a basic type, and is not in pureStdReads", key, sig.Params().At(i).Type())
			}
		}
	}
	for key := range pureStdFuncs {
		i := strings.LastIndex(key, ".")
		fn := pkgs[key[:i]].Scope().Lookup(key[i+1:]).(*types.Func)
		res := fn.Type().(*types.Signature).Results()
		for j := 0; j < res.Len(); j++ {
			if !pureStdResult(res.At(j).Type()) {
				t.Errorf("%s gives %s: a pure method could call its methods through an interface (issue #787); only basic types, slices of them and error", key, res.At(j).Type())
			}
		}
	}
	for key := range pureStdReads {
		if !pureStdFuncs[key] {
			t.Errorf("%s is in pureStdReads but not in pureStdFuncs", key)
		}
	}
	for _, key := range []string{"errors.Is", "errors.As", "errors.Unwrap", "unicode/utf8.EncodeRune", "unicode/utf8.AppendRune",
		"strconv.AppendInt", "strings.Map", "strings.FieldsFunc", "strings.IndexFunc", "strings.TrimFunc", "unicode.Is"} {
		if pureStdFuncs[key] {
			t.Errorf("%s is in pureStdFuncs: it writes memory of the caller or calls code of an argument (issue #769)", key)
		}
	}
}

// pureStdResult tells if a value of type ty has no method that a pure method
// could call: a basic type, a slice of one, or error (whose dynamic value of
// the standard library has a read-only Error method).
func pureStdResult(ty types.Type) bool {
	if types.Identical(ty, types.Universe.Lookup("error").Type()) {
		return true
	}
	if sl, ok := ty.(*types.Slice); ok {
		ty = sl.Elem()
	}
	b, ok := ty.(*types.Basic)
	return ok && b.Kind() != types.UnsafePointer
}
