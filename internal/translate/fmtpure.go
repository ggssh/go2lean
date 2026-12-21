package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
)

// String and Error methods that fmt calls (issue #643).
//
// fmt calls the String method of an argument that has one, and the Error
// method of an error. The model of a print call is an opaque function of
// its arguments (output calls ignore the text; fmtOpaque), and the model of
// an error reads its Error method on the default heap and drops the state
// that it gives. So a String or Error method with an effect (a write of a
// variable or of the receiver, a call that writes) loses the effect, and a
// method that reads a variable of the package or memory behind a pointer
// reads the wrong value. fmtpure.go decides if the method has neither, and
// checkFmtHooks (fmtformat.go) rejects an argument that has a method that
// is not pure.
//
// A pure method (the conservative rule): its body, and the bodies of the
// functions and methods of the package that it calls, have only
//   - reads of the parameters, the receiver and its fields (also of a value
//     inside it), constants and locals;
//   - assignments to local variables (not to a field, an element or memory
//     behind a pointer), if, for, range (not of a channel), switch;
//   - conversions, len, cap, min, max, make, new, and calls of the
//     functions of strings, strconv, unicode, unicode/utf8, math, errors,
//     fmt.Sprint, Sprintf, Sprintln and Errorf, and of a local
//     strings.Builder (and fmt.Fprint* to it);
//   - a call of an interface method whose every implementation in the
//     program is pure.
//
// Not pure: a variable of the package (its value is not in the default
// heap of the model of an error), a pointer other than the receiver, a
// function value, a closure, panic, go, defer, a channel, append and copy
// (they write the memory of an argument), and a method of another package
// that is not the standard library (its body is not known here).
// fmt also recovers a panic of the method and prints text for it, which the
// model does not have: a panic is not pure either, but an index or a nil
// dereference that panics is not detected.

const (
	purityUnknown = iota
	purityRunning
	purityPure
	purityImpure
)

type purity struct {
	state  int
	reason string
}

// declOf gives the declaration of a function or method of the package.
func (t *translator) declOf(fn *types.Func) *ast.FuncDecl {
	if t.fmtDecls == nil {
		t.fmtDecls = map[types.Object]*ast.FuncDecl{}
		for _, file := range t.files {
			for _, d := range file.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok {
					if o := t.info.Defs[fd.Name]; o != nil {
						t.fmtDecls[o] = fd
					}
				}
			}
		}
	}
	return t.fmtDecls[fn.Origin()]
}

// impurity gives why fn is not pure, or "" if it is.
func (t *translator) impurity(fn *types.Func) string {
	fn = fn.Origin()
	if t.fmtPure == nil {
		t.fmtPure = map[*types.Func]*purity{}
	}
	if p := t.fmtPure[fn]; p != nil {
		if p.state == purityImpure {
			return p.reason
		}
		return ""
	}
	p := &purity{state: purityRunning}
	t.fmtPure[fn] = p
	reason := t.bodyImpurity(fn)
	if reason == "" {
		p.state = purityPure
	} else {
		p.state, p.reason = purityImpure, reason
	}
	return reason
}

func (t *translator) bodyImpurity(fn *types.Func) string {
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		return "its body is not known (a method of another package)"
	}
	var recv types.Object
	if fd.Recv != nil && len(fd.Recv.List) == 1 && len(fd.Recv.List[0].Names) == 1 {
		recv = t.info.Defs[fd.Recv.List[0].Names[0]]
	}
	reason := ""
	fail := func(n ast.Node, why string) bool {
		if reason == "" {
			pos := t.fset.Position(n.Pos())
			reason = why + " (line " + strconv.Itoa(pos.Line) + ")"
		}
		return false
	}
	isLocal := func(o types.Object) bool {
		v, ok := o.(*types.Var)
		return ok && !v.IsField() && v.Parent() != nil && v.Pkg() != nil && v.Parent() != v.Pkg().Scope()
	}
	checkLhs := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return fail(e, "it writes a field, an element or memory behind a pointer")
		}
		if id.Name == "_" {
			return true
		}
		if o := t.info.ObjectOf(id); o == nil || !isLocal(o) {
			return fail(e, "it writes the variable "+id.Name+", which is not local")
		}
		return true
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if reason != "" {
			return false
		}
		switch n := n.(type) {
		case *ast.FuncLit:
			return fail(n, "it has a function literal")
		case *ast.GoStmt, *ast.DeferStmt, *ast.SendStmt, *ast.SelectStmt:
			return fail(n, "it uses a goroutine, defer or a channel")
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				return fail(n, "it receives from a channel")
			}
			if n.Op == token.AND {
				if _, ok := ast.Unparen(n.X).(*ast.CompositeLit); !ok {
					return fail(n, "it takes an address")
				}
			}
		case *ast.AssignStmt:
			if n.Tok != token.DEFINE {
				for _, l := range n.Lhs {
					if !checkLhs(l) {
						return false
					}
				}
			}
		case *ast.IncDecStmt:
			return checkLhs(n.X)
		case *ast.RangeStmt:
			if tv, ok := t.info.Types[n.X]; ok {
				if _, isChan := tv.Type.Underlying().(*types.Chan); isChan {
					return fail(n, "it ranges over a channel")
				}
			}
			if n.Tok == token.ASSIGN {
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l != nil && !checkLhs(l) {
						return false
					}
				}
			}
		case *ast.Ident:
			if v, ok := t.info.Uses[n].(*types.Var); ok && !v.IsField() && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				return fail(n, "it reads the variable "+n.Name+" of a package")
			}
		case *ast.StarExpr:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); !ok || recv == nil || t.info.Uses[id] != recv {
				if tv, ok := t.info.Types[n]; !ok || !tv.IsType() {
					return fail(n, "it reads memory behind a pointer that is not the receiver")
				}
			}
		case *ast.SelectorExpr:
			if s := t.info.Selections[n]; s != nil && s.Kind() == types.FieldVal && s.Indirect() {
				if id, ok := ast.Unparen(n.X).(*ast.Ident); !ok || recv == nil || t.info.Uses[id] != recv || len(s.Index()) != 1 {
					return fail(n, "it reads memory behind a pointer that is not the receiver")
				}
			}
		case *ast.CallExpr:
			if why := t.callImpurity(n, isLocal); why != "" {
				return fail(n, why)
			}
		}
		return true
	})
	return reason
}

var pureStdPkgs = map[string]bool{"strings": true, "strconv": true, "unicode": true, "unicode/utf8": true, "math": true, "errors": true}

// callImpurity tells why a call is not allowed in a pure method, or "".
func (t *translator) callImpurity(c *ast.CallExpr, isLocal func(types.Object) bool) string {
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		return "" // a conversion
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch b.Name() {
			case "len", "cap", "min", "max", "make", "new":
				return ""
			}
			return "it calls the builtin " + b.Name()
		}
	}
	// A method of an interface: each implementation must be pure.
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			if iface, ok := s.Recv().Underlying().(*types.Interface); ok {
				return t.interfaceImpurity(s.Recv(), iface, sel.Sel.Name)
			}
		}
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return "it calls a function value"
	}
	path := fn.Pkg().Path()
	sig := fn.Type().(*types.Signature)
	if fn.Pkg() == t.pkg {
		if why := t.impurity(fn); why != "" {
			return "it calls " + fn.Name() + ", which is not pure: " + why
		}
		return ""
	}
	if sig.Recv() == nil {
		if pureStdPkgs[path] {
			return ""
		}
		if path == "fmt" {
			switch fn.Name() {
			case "Sprint", "Sprintf", "Sprintln", "Errorf":
				return ""
			case "Fprint", "Fprintf", "Fprintln":
				if len(c.Args) > 0 {
					if u, ok := ast.Unparen(c.Args[0]).(*ast.UnaryExpr); ok && u.Op == token.AND && t.localBuilder(u.X, isLocal) {
						return ""
					}
				}
			}
		}
		return "it calls " + path + "." + fn.Name()
	}
	// A method of the standard library on a local strings.Builder.
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && path == "strings" && t.localBuilder(sel.X, isLocal) {
		return ""
	}
	if pureStdPkgs[path] && path == "strings" {
		// strings.Reader and the like keep state.
		return "it calls a method of " + path
	}
	return "it calls a method of " + path + " (or of a package whose body is not known)"
}

// localBuilder tells if e is a local variable of type strings.Builder.
func (t *translator) localBuilder(e ast.Expr, isLocal func(types.Object) bool) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	o := t.info.Uses[id]
	if o == nil || !isLocal(o) {
		return false
	}
	n, ok := types.Unalias(o.Type()).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "strings" && n.Obj().Name() == "Builder"
}

// interfaceImpurity: a call of method name of an interface is pure if the
// method of each type of the program that implements it is pure.
func (t *translator) interfaceImpurity(recv types.Type, iface *types.Interface, name string) string {
	for _, n := range t.userNamedTypes() {
		if _, isIface := n.Underlying().(*types.Interface); isIface {
			continue
		}
		// A generic type by its origin (issue #659): impurity is of the
		// origin of a method.
		for _, c := range []types.Type{n, types.NewPointer(n)} {
			if !mayImplement(c, n, iface) {
				continue
			}
			obj, _, _ := types.LookupFieldOrMethod(c, true, n.Obj().Pkg(), name)
			if fn, ok := obj.(*types.Func); ok {
				if why := t.impurity(fn); why != "" {
					return "it calls " + name + " of an interface, and " + types.TypeString(c, t.qualifier) + " has one that is not pure: " + why
				}
			}
		}
	}
	return ""
}
