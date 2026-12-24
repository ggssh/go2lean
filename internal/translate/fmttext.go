package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The text of an error of another module (issue #930).
//
// The model of a print call is a function of its arguments, so two prints of
// one value give the same text. No model has the code of another module, and
// what that code changes is not known here: a function of it can write the
// memory that a method reads (issue #942 is the same for the standard
// library), and a range over a map has another order each time (issue #953).
// So a String or Error method of another module counts as pure only if it also
// gives one text for one value: the value holds no memory that other code can
// have, and the body, with the functions that it calls, has nothing that can
// differ between two calls. The purity rule already rejects a read of a
// variable that can change, of time and of other state.

// textImpurity gives why the method fn of a value of type ty is not pure, or,
// for a method of another module, can give two texts for one value; or "".
func (t *translator) textImpurity(ty types.Type, fn *types.Func) string {
	if why := t.impurity(fn); why != "" {
		return why
	}
	p := fn.Pkg()
	why, ok := "", true
	switch {
	case p == nil || p != t.pkg && isStdPath(p.Path()):
		return ""
	case p == t.pkg:
		if !t.opts.source {
			return ""
		}
		why = t.textVaries(fn)
	default:
		m := t.depModelOf(fn)
		if m.err != errOtherModule {
			return ""
		}
		if why, ok = m.varies[funcKey(fn)]; !ok {
			why = "package " + p.Path() + " does not say if it is constant"
		}
	}
	if why == "" && holdsMemory(ty, map[types.Type]bool{}) {
		why = "a value of type " + types.TypeString(ty, t.qualifier) + " holds memory that other code can write"
	}
	if why == "" {
		return ""
	}
	return "it is of another module, and its text can change between two calls: " + why
}

// textVaries gives why fn, a pure function of the package, can give two
// results for the same arguments with no write between the calls, or "".
func (t *translator) textVaries(fn *types.Func) string {
	fn = fn.Origin()
	if t.varies == nil {
		t.varies = map[*types.Func]*string{}
	}
	if why := t.varies[fn]; why != nil {
		return *why
	}
	why := ""
	t.varies[fn] = &why
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		why = "its body is not known"
		return why
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if why == "" {
			if w := t.nodeVaries(n); w != "" {
				why = w + " (" + t.shortPos(n.Pos()) + ")"
			}
		}
		return why == ""
	})
	return why
}

// nodeVaries gives why the node n itself can differ between two calls, or "".
func (t *translator) nodeVaries(n ast.Node) string {
	switch n := n.(type) {
	case *ast.RangeStmt:
		if _, ok := t.info.TypeOf(n.X).Underlying().(*types.Map); ok {
			return "it ranges over a map, in no fixed order"
		}
	case *ast.BinaryExpr:
		if _, ok := t.info.TypeOf(n.X).Underlying().(*types.Pointer); ok && (n.Op == token.EQL || n.Op == token.NEQ) {
			return "it compares pointers"
		}
	case *ast.CallExpr:
		if b, ok := t.builtinName(n); ok {
			if b == "cap" {
				return "it reads a capacity"
			}
			return ""
		}
		if t.info.Types[n.Fun].IsType() {
			return ""
		}
		fn := t.callee(n)
		if fn == nil || fn.Pkg() == nil {
			// The purity rule rejects a function value, and takes Error of an
			// error by the types that have it, each with textImpurity.
			return ""
		}
		if fn.Pkg() == t.pkg {
			return t.textVaries(fn)
		}
		if fn.Pkg().Path() == "fmt" {
			args := n.Args
			if len(args) > 0 && fn.Name()[0] == 'F' {
				args = args[1:] // the writer, a local strings.Builder
			}
			// fmt can print an address. The methods that it calls are those of
			// types that the purity rule asks for with textImpurity.
			for _, a := range args {
				if ty := t.info.TypeOf(a); ty == nil || holdsMemory(ty, map[types.Type]bool{}) {
					return "it prints a value that holds memory, which can print an address"
				}
			}
		}
	}
	return ""
}
