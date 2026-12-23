package diff

import (
	"fmt"
	"go/types"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// The types of other packages of the program (issue #146). A struct of the
// package under test can have a field whose type is a struct of another
// package, and a function a parameter or a result of a named type of one.
// The Lean side prints a value with GoShow, so each struct of another
// package that the values reach needs an instance too, under its Lean name
// (the namespace of its package, from the root). The Go side imports the
// package by a name of its own (goDepAlias), and names the type with it.

// testDeps gives the Lean namespace of each other package of the program
// that the package under test uses, by import path. Set it with testPkg
// (setTestPkg), under testPkgMu.
var testDeps map[string]string

// testImports gives the import paths of the packages that the Go test has
// named since setTestPkg, in the order of their numbers (goDepAlias).
var testImports []string

// setTestPkg sets testPkg, testDeps and testImports for the translation res.
func setTestPkg(res *translate.Result) {
	testPkg = res.Package
	testDeps = map[string]string{}
	testImports = nil
	for _, d := range res.Deps {
		testDeps[d.Path] = d.Namespace
	}
}

// depNamed gives the Lean name of n, a named type of another package of the
// program, or "" if it is not one.
func depNamed(n *types.Named) string {
	p := n.Obj().Pkg()
	if p == nil || p == testPkg || n.TypeArgs().Len() > 0 {
		return ""
	}
	ns, ok := testDeps[p.Path()]
	if !ok {
		return ""
	}
	return "_root_." + ns + "." + translate.LeanName(n.Obj().Name())
}

// leanNames tells if the Lean side can print a struct in t: each struct of
// another package in it has a Lean name here (depNamed). It has none if its
// package is not one that the package under test imports, or if it is an
// instance of a generic type. The Lean library prints the structs of the
// standard library. A type with an Error method is printed with it, whatever
// its fields are.
func leanNames(t types.Type) bool {
	t = types.Unalias(t)
	if stateKind(t) != "" {
		return true
	}
	if n, ok := t.(*types.Named); ok {
		if _, isStruct := n.Underlying().(*types.Struct); isStruct {
			if p := n.Obj().Pkg(); p != testPkg && depNamed(n) == "" {
				return p != nil && translate.IsStdPath(p.Path())
			}
			if printsError(n) {
				return true
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !leanNames(u.Field(i).Type()) {
				return false
			}
		}
	case *types.Slice:
		return leanNames(u.Elem())
	case *types.Array:
		return leanNames(u.Elem())
	case *types.Map:
		return leanNames(u.Key()) && leanNames(u.Elem())
	}
	return true
}

// leanPrints tells if the Lean side can print a value of type t.
func leanPrints(t types.Type) bool { return supported(t) && leanNames(t) }

// leanShowInstances gives the GoShow instances of the structs of other
// packages that the structs of res and the functions fns (the ones that the
// test calls) reach, each after the ones of its fields, and then the ones of
// the structs of the package. A struct that has no Lean name here, or that
// holds one, gets none: a function that prints it cannot be tested, but the
// others can.
func leanShowInstances(res *translate.Result, fns []translate.Func) string {
	var b strings.Builder
	seen := map[types.Type]bool{}
	var visit func(t types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if seen[t] {
			return
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				visit(u.Field(i).Type())
			}
			if n, ok := t.(*types.Named); ok && leanPrints(n) {
				if name := depNamed(n); name != "" {
					b.WriteString(leanShowInstanceAs(n.Obj(), name))
				}
			}
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		case *types.Pointer:
			visit(u.Elem())
		}
	}
	for _, s := range res.Structs {
		visit(s.Type())
	}
	for _, fn := range fns {
		sig := fn.Obj.Type().(*types.Signature)
		for _, p := range allParams(sig) {
			visit(p.Type())
		}
		for i := 0; i < sig.Results().Len(); i++ {
			visit(sig.Results().At(i).Type())
		}
	}
	for _, s := range res.Structs {
		// A struct with a pointer or a function field has no inputs and no
		// instance.
		if leanPrints(s.Type()) {
			b.WriteString(leanShowInstance(s))
		}
	}
	return b.String()
}

// calledFuncs gives the functions of calls, each once.
func calledFuncs(calls []call) []translate.Func {
	var fns []translate.Func
	seen := map[string]bool{}
	for _, c := range calls {
		if !seen[c.fn.Name] {
			seen[c.fn.Name] = true
			fns = append(fns, c.fn)
		}
	}
	return fns
}

// goTestImports are the packages that every Go test file imports, by their
// own names. The test names another package by goDepAlias.
var goTestImports = map[string]bool{"bytes": true, "fmt": true, "math": true, "strings": true, "testing": true, "time": true}

// goDepAlias gives the name by which the Go test imports the package path: a
// name of its own, because the name of the package can be taken in the test
// (a predeclared name such as len, a declaration of the package under test or
// of its _test.go files, a helper, a variable, or another package of the same
// name).
func goDepAlias(path string) string {
	for i, p := range testImports {
		if p == path {
			return fmt.Sprintf("go2leanDep%d", i)
		}
	}
	testImports = append(testImports, path)
	return fmt.Sprintf("go2leanDep%d", len(testImports)-1)
}

// goDepImports gives the imports of the packages that body, the text of the
// Go test, names by goDepAlias.
func goDepImports(body string) string {
	var b strings.Builder
	for i, p := range testImports {
		// Not one that only a text that is not in the test names: Go rejects
		// an import that is not used.
		if name := fmt.Sprintf("go2leanDep%d", i); strings.Contains(body, name+".") {
			fmt.Fprintf(&b, "import %s %q\n", name, p)
		}
	}
	if b.Len() > 0 {
		b.WriteString("\n")
	}
	return b.String()
}
