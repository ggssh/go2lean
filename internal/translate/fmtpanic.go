package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
	"strconv"
	"strings"
)

// String and Error methods that can panic (issue #930).
//
// fmt recovers a panic of a String or Error method that it calls, so the
// purity rule (fmtpure.go) permits one. A direct call does not: err.Error(),
// here or in code of another package that gets the error, ends the function,
// and the model of an error type that it does not have gives a text. So for
// these uses a method must also be one that cannot panic: a method that the
// model of this package has with its contract, whose proof shows it, or one
// whose body has nothing that can panic (canPanic, which fails closed). The
// proofs of another package do not count: nothing says that they are checked.
//
// Trusted: an error or a Stringer in an interface is not a nil pointer
// (docs/trust.md). The contract of a method of the model says it with
// //lean:requires e != nil. A nil pointer or interface that is embedded in a
// value is not trusted: a promoted method reads through it (embedsNil).

// panicStd is the functions of pureStdFuncs that can panic for some
// arguments. The others are total.
var panicStd = map[string]bool{
	"strings.Repeat": true, "strconv.FormatInt": true, "strconv.FormatUint": true, "strconv.FormatFloat": true,
	"strconv.FormatComplex": true, "strconv.ParseFloat": true, "strconv.ParseComplex": true,
}

// textPanic gives the String or Error method of ty that can panic if code of
// the program calls it itself, and why, or "" if none can.
func (t *translator) textPanic(ty types.Type) (name, why string) {
	for _, s := range t.textMethods(ty) {
		fn := s.Obj().(*types.Func)
		why := ""
		if embedsNil(s) {
			why = "it is the method of an embedded pointer or interface, which can be nil"
		} else if p := fn.Pkg(); p == t.pkg {
			why = t.methodPanic(fn.Origin())
		} else if p != nil && !isStdPath(p.Path()) {
			why = t.depModelOf(fn).panicOf(fn)
		}
		if why != "" {
			return fn.Name(), "it can panic, and fmt recovers that, but a direct call does not: " + why
		}
	}
	return "", ""
}

// embedsNil tells if the method s is promoted through an embedded field that is
// a pointer or an interface.
func embedsNil(s *types.Selection) bool {
	ty := s.Recv()
	index := s.Index()
	for _, i := range index[:len(index)-1] {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem()
		}
		st, ok := ty.Underlying().(*types.Struct)
		if !ok {
			return true
		}
		ty = st.Field(i).Type()
		switch ty.Underlying().(type) {
		case *types.Pointer, *types.Interface:
			return true
		}
	}
	return false
}

// panicOf is methodPanic for a method of the package of m.
func (m *depModel) panicOf(fn *types.Func) string {
	why, ok := m.panics[funcKey(fn)]
	if !ok {
		return "package " + fn.Pkg().Path() + " does not say if it can"
	}
	return why
}

// methodPanic gives why fn, a method of the package, can panic, or "" if its
// contract or its body shows that it cannot.
func (t *translator) methodPanic(fn *types.Func) string {
	if t.panicFree(fn) {
		return ""
	}
	return t.canPanic(fn)
}

// panicFree tells if the model has the method fn with a contract that says that it
// does not panic for any receiver but nil. The check of this package proves it;
// no one need check the proofs of a package that another one imports.
func (t *translator) panicFree(fn *types.Func) bool {
	fd := t.declOf(fn)
	if fd == nil || fd.Recv == nil || t.scope == nil || t.opts.Imported || t.scope.why[fn] != "" || fn.Type().(*types.Signature).RecvTypeParams().Len() > 0 {
		return false
	}
	recv := ""
	if len(fd.Recv.List[0].Names) == 1 {
		recv = fd.Recv.List[0].Names[0].Name
	}
	if fd.Doc != nil {
		for _, c := range fd.Doc.List {
			switch kind, _, _ := cutDirective(c); kind {
			case "may_panic", "trusted":
				return false
			case "requires":
				// The receiver is trusted not to be nil. Another one can be false.
				if _, text, _ := cutDirective(c); recv == "" || strings.TrimSpace(text) != recv+" != nil" {
					return false
				}
			}
		}
	}
	return true
}

// canPanic gives why the body of fn, a function of the package, can panic, or
// "" if nothing in it can. It reads fn alone, so a recursion ends at the
// functions that it has seen; the purity rule rejects one that does not end.
func (t *translator) canPanic(fn *types.Func) string {
	if t.panics == nil {
		t.panics = map[*types.Func]*string{}
	}
	if why := t.panics[fn]; why != nil {
		return *why
	}
	why := ""
	t.panics[fn] = &why
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		why = "its body is not known"
		return why
	}
	var recv types.Object
	if fd.Recv != nil && len(fd.Recv.List) == 1 && len(fd.Recv.List[0].Names) == 1 {
		recv = t.info.Defs[fd.Recv.List[0].Names[0]]
	}
	if recv != nil && t.assignsVar(fd.Body, recv) {
		recv = nil // it can be nil after r = r.next
	}
	isRecv := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && recv != nil && t.info.Uses[id] == recv
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if why == "" {
			if w := t.nodePanic(n, isRecv); w != "" {
				why = w + " (" + t.shortPos(n.Pos()) + ")"
			}
		}
		return why == ""
	})
	return why
}

// nodePanic gives why the node n itself can panic, or "".
func (t *translator) nodePanic(n ast.Node, isRecv func(ast.Expr) bool) string {
	under := func(e ast.Expr) types.Type {
		if ty := t.info.TypeOf(e); ty != nil {
			return ty.Underlying()
		}
		return types.Typ[types.Invalid]
	}
	isConst := func(e ast.Expr) bool { return t.info.Types[e].Value != nil }
	switch n := n.(type) {
	case *ast.IndexExpr:
		if tv := t.info.Types[n.X]; !tv.IsValue() {
			return "" // an instance of a generic function or type
		}
		if m, ok := under(n.X).(*types.Map); ok {
			if types.Comparable(m.Key()) && !opensType(m.Key(), map[types.Type]bool{}) {
				return ""
			}
			return "it reads a map with a key that can hold any value"
		}
		if _, ok := under(n.X).(*types.Array); ok && isConst(n.Index) {
			return ""
		}
		return "it reads an element by its index"
	case *ast.SliceExpr:
		return "it takes a part of a string or a slice"
	case *ast.StarExpr:
		if t.info.Types[n].IsType() || isRecv(n.X) {
			return ""
		}
		return "it reads through a pointer"
	case *ast.SelectorExpr:
		s := t.info.Selections[n]
		if s == nil || !s.Indirect() || isRecv(n.X) && len(s.Index()) == 1 {
			return ""
		}
		return "it reads through a pointer"
	case *ast.RangeStmt:
		if _, ok := under(n.X).(*types.Pointer); ok {
			return "it reads through a pointer"
		}
	case *ast.TypeAssertExpr:
		if n.Type != nil {
			return "it has a type assertion"
		}
	case *ast.BinaryExpr:
		return t.binaryPanic(n.Op, n.X, n.Y)
	case *ast.AssignStmt:
		if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
			return t.binaryPanic(assignOp(n.Tok), n.Lhs[0], n.Rhs[0])
		}
		for _, l := range n.Lhs {
			if _, ok := ast.Unparen(l).(*ast.Ident); !ok {
				return "it assigns to an element or a field"
			}
		}
	case *ast.SwitchStmt:
		if n.Tag != nil && opensType(t.info.TypeOf(n.Tag), map[types.Type]bool{}) {
			return "it compares interface values"
		}
	case *ast.CallExpr:
		return t.callPanic(n)
	}
	return ""
}

// binaryPanic gives why the operation can panic, or "".
func (t *translator) binaryPanic(op token.Token, x, y ast.Expr) string {
	c := t.info.Types[y].Value
	switch op {
	case token.QUO, token.REM:
		b, ok := t.info.TypeOf(x).Underlying().(*types.Basic)
		if c == nil && (!ok || b.Info()&types.IsInteger != 0) {
			return "it divides by a value that can be 0"
		}
	case token.SHL, token.SHR:
		b, ok := t.info.TypeOf(y).Underlying().(*types.Basic)
		if c == nil && (!ok || b.Info()&types.IsUnsigned == 0) {
			return "it shifts by a value that can be negative"
		}
	case token.EQL, token.NEQ:
		if !isNil(t.info, x) && !isNil(t.info, y) && opensType(t.info.TypeOf(x), map[types.Type]bool{}) {
			return "it compares interface values"
		}
	}
	return ""
}

// isBuilderMethod tells if sig is of a method of *strings.Builder.
func isBuilderMethod(sig *types.Signature) bool {
	p, ok := sig.Recv().Type().(*types.Pointer)
	return ok && isStringsBuilder(p.Elem())
}

// shortPos gives the file and the line of pos.
func (t *translator) shortPos(pos token.Pos) string {
	p := t.fset.Position(pos)
	return filepath.Base(p.Filename) + ":" + strconv.Itoa(p.Line)
}

// filePos is shortPos with the column. The error of a dependency has the whole path
// of the file in its position, which differs between two computers.
func (t *translator) filePos(pos token.Pos) string {
	return t.shortPos(pos) + ":" + strconv.Itoa(t.fset.Position(pos).Column)
}

// assignOp gives the operation of an assignment such as x /= y.
func assignOp(tok token.Token) token.Token {
	return tok + (token.ADD - token.ADD_ASSIGN)
}

// callPanic gives why the call c can panic, or "".
func (t *translator) callPanic(c *ast.CallExpr) string {
	if b, ok := t.builtinName(c); ok {
		switch b {
		case "len", "cap", "min", "max", "new", "append":
			return ""
		}
		return "it calls the builtin " + b
	}
	if t.info.Types[c.Fun].IsType() {
		switch t.info.TypeOf(c).Underlying().(type) {
		case *types.Array, *types.Pointer:
			return "it converts to an array or a pointer"
		}
		return ""
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return "it calls a function value or a method of an interface"
	}
	path := fn.Pkg().Path()
	sig := fn.Type().(*types.Signature)
	switch {
	case sig.Recv() != nil && types.IsInterface(sig.Recv().Type()):
		return "it calls a method of an interface"
	case fn.Pkg() == t.pkg:
		if why := t.canPanic(fn.Origin()); why != "" {
			return "it calls " + t.funcLabel(fn) + ", which can panic: " + why
		}
		return ""
	case path == "fmt" || sig.Recv() != nil && isBuilderMethod(sig) && fn.Name() != "Grow":
		return "" // fmt recovers the panics of the methods that it calls
	case sig.Recv() == nil && pureStdFuncs[path+"."+fn.Name()] && !panicStd[path+"."+fn.Name()]:
		return ""
	case path == "strconv" && (fn.Name() == "FormatInt" || fn.Name() == "FormatUint") && len(c.Args) == 2 && t.constIn(c.Args[1], 2, 36):
		return ""
	case !isStdPath(path):
		return t.depModelOf(fn).panicOf(fn)
	}
	return "it calls " + fn.Name() + " of " + path
}

// constIn tells if e is an integer constant from lo to hi.
func (t *translator) constIn(e ast.Expr, lo, hi int64) bool {
	v := t.info.Types[e].Value
	if v == nil {
		return false
	}
	n, exact := constant.Int64Val(constant.ToInt(v))
	return exact && lo <= n && n <= hi
}

// errorPanic is textPanic for the method Error of ty alone.
func (t *translator) errorPanic(ty types.Type) string {
	if name, why := t.textPanic(ty); name == "Error" {
		return why
	}
	return ""
}
