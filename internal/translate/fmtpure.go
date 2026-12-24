package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"strconv"
	"strings"
)

// String and Error methods that fmt calls (issues #643, #769).
//
// fmt calls the String method of an argument that has one, and the Error
// method of an error. The model of a print call is an opaque function of
// its arguments (output calls ignore the text; fmtOpaque), and the model of
// an error reads its Error method on the default heap and drops the state
// that it gives. So a String or Error method with an effect (a write of a
// variable or of the receiver, a call that writes) loses the effect, a
// method that reads a variable of the package or memory behind a pointer
// reads the wrong value, and a method that does not return (a loop that
// does not end, a recursion that ends in a stack overflow, which is a fatal
// error that fmt does not recover) makes the model return where Go does
// not. fmtpure.go decides if the method has none of these, and
// checkFmtHooks (fmtformat.go) rejects an argument that has a method that
// is not pure.
//
// A pure method (the conservative rule, which fails closed): its body, and
// the bodies of the functions and methods of the package that it calls,
// have only
//   - reads of the parameters, the receiver and its fields (also of a value
//     inside it), constants and locals;
//   - assignments to local variables (not to a field, an element or memory
//     behind a pointer), if, switch, a range over a slice, an array, a
//     string, a map or an integer, and a for loop that counts up to a fixed
//     bound (countingLoop);
//   - conversions (not to such a type), len, cap, min, max, make, new, the functions of the
//     standard library in pureStdFuncs (by name: each only reads its
//     arguments, calls no method or function value of them, and reads no
//     variable that the program can change), methods of a local
//     strings.Builder, fmt.Sprint, Sprintf, Sprintln, Errorf and Fprint*
//     to a local strings.Builder whose arguments fmt prints with no
//     user-defined method that is not pure (fmtCallHook, the same rule as
//     for any print call);
//   - a call of Error() of an interface whose every implementation in the
//     program is pure (issue #787: any other interface method can be one of
//     a value of the standard library, whose body is not checked).
// It makes no value of a type of the standard library with methods by a
// composite literal, new, a conversion or var (only var sb strings.Builder:
// holdsStdTypeWithMethods; make([]time.Time, 1) and a literal of a struct
// of the program with such a field give zero values or copies, whose
// methods it cannot call) and uses no function as
// a value, so its interface values hold types of the program or the errors
// that pureStdFuncs give (TestPureStdFuncs: only basic types, slices of
// them and error).
//
// Not pure: a variable of the package (its value is not in the default
// heap of the model of an error), *p and a field through a pointer other
// than the receiver (an element of a pointer to an array, t.P[0], and the
// receiver of a method of the program that it calls, t.P.Get(), are reads
// that are accepted), an unsafe.Pointer (a read through it can fault), a
// function value, a closure, panic, go, defer, a channel, goto, append and
// copy (they write the memory of an argument), a range over a function, a
// loop that need not end, a call of a function or method of another package
// that is not the standard library, and recursion: a call of a
// function or method that is still being decided (purityRunning), directly,
// through another function, through an interface method, or through a print
// call whose argument fmt prints with that method (a String that prints its
// receiver, a field, an element or a wrapped value of its own type). A
// recursion can end on acyclic data, but a pointer, a slice, a map or an
// interface can make the data a cycle, so the rule does not try.
// fmt also recovers a panic of the method and prints text for it, which the
// model does not have: a panic is not pure either, but an index or a nil
// dereference that panics is not detected (fmt recovers it, and the text is
// not in the model). A fatal error of the run time that comes from the
// size of the data is not detected either, as anywhere in the model: out of
// memory for a large make or strings.Repeat, and a stack overflow when an
// Error method prints a very deep error (shrinkCycle: the recursion ends,
// but it is as deep as the error).
//
// A String or Error method of another package of the module that fmt can
// call here is decided by the translation of its own package (depPurity,
// issue #731), with the rule above and two changes, because that package
// does not see the types of the packages that import it: a call of a method
// of an interface, Error too, is not pure, and neither is a print of a value
// whose type can hold an interface, a type parameter or a function
// (opensType). The source decides, also if the model of its package leaves the
// method out or if the package does not translate. A method of a package of
// another module must also give one text for one value (fmttext.go).

const (
	purityUnknown = iota
	purityRunning
	purityPure
	purityImpure
)

type purity struct {
	state  int
	reason string
	// shrinks: the call that started deciding the function is an Error
	// call on an error field of the receiver of the function before it on
	// fmtStack (fmtShrink).
	shrinks bool
	// provisional: the function is pure if a function before it on fmtStack
	// is; its result is not kept (shrinkCycle).
	provisional bool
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
		switch p.state {
		case purityImpure:
			return p.reason
		case purityRunning:
			// A call of fn while fn is being decided: a recursion, which
			// need not end (issue #769), unless it goes down an error
			// (shrinkCycle). Not cached: fn is decided by its own body,
			// which this makes impure.
			if t.fmtShrink && t.shrinkCycle(fn) {
				return ""
			}
			return "it can call " + t.funcLabel(fn) + " again before that returns (a recursion that does not end is a fatal stack overflow, which fmt does not recover)"
		}
		return ""
	}
	p := &purity{state: purityRunning, shrinks: t.fmtShrink}
	t.fmtPure[fn] = p
	t.fmtStack = append(t.fmtStack, fn)
	shrink := t.fmtShrink
	t.fmtShrink = false
	reason := t.bodyImpurity(fn)
	t.fmtShrink = shrink
	t.fmtStack = t.fmtStack[:len(t.fmtStack)-1]
	switch {
	case reason != "":
		p.state, p.reason = purityImpure, reason
	case p.provisional:
		// Pure if a function that is still being decided is: decide it
		// again when it is asked for next.
		delete(t.fmtPure, fn)
	default:
		p.state = purityPure
	}
	return reason
}

// shrinkCycle tells if a recursion back to fn, which is being decided,
// ends: fn and each function after it on fmtStack is an Error method, and
// each call in the cycle (fmtShrink, and shrinks of each one after fn) is
// an Error call on an error field of the receiver of the caller. The
// errors of the model are finite trees (Err in lean/Go2Lean/Str.lean; a
// pointer as an error is only &T{…}, so a program in the subset cannot
// make an error that wraps itself), and each call goes to a value inside
// the one before it, so the cycle cannot go on forever (it can go as deep as
// the error, which can overflow the stack: not detected). Each function after
// fn is then pure only if fn is: it is marked provisional.
func (t *translator) shrinkCycle(fn *types.Func) bool {
	k := -1
	for i, g := range t.fmtStack {
		if g == fn {
			k = i
		}
	}
	if k < 0 || !isErrorMethod(fn) {
		return false
	}
	for _, g := range t.fmtStack[k+1:] {
		if p := t.fmtPure[g]; p == nil || !p.shrinks || !isErrorMethod(g) {
			return false
		}
	}
	for _, g := range t.fmtStack[k+1:] {
		t.fmtPure[g].provisional = true
	}
	return true
}

// isErrorMethod tells if fn is a method Error() string.
func isErrorMethod(fn *types.Func) bool {
	sig, ok := fn.Type().(*types.Signature)
	return ok && sig.Recv() != nil && fn.Name() == "Error" && isGoStringMethod(fn)
}

// shrinkArg tells if e, in the body of the function that is being decided,
// is a field of type error of its receiver, that function is an Error
// method, and its body does not assign the receiver (shrinkCycle).
func (t *translator) shrinkArg(e ast.Expr) bool {
	if len(t.fmtStack) == 0 {
		return false
	}
	fn := t.fmtStack[len(t.fmtStack)-1]
	if !isErrorMethod(fn) {
		return false
	}
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
		return false
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	if !ok {
		return false
	}
	recv := t.recvVar(fn)
	if o := t.info.Uses[id]; o == nil || o != recv {
		return false
	}
	// A value receiver can be assigned (e = E{Err: e}): then e.Err is not
	// inside the receiver that the method was called on.
	if t.assignsVar(t.declOf(fn).Body, recv) {
		return false
	}
	return types.Identical(s.Type(), types.Universe.Lookup("error").Type())
}

// assignsVar tells if body assigns v (=, op=, ++, --, a range with =, or
// &v).
func (t *translator) assignsVar(body ast.Node, v types.Object) bool {
	found := false
	is := func(e ast.Expr) {
		if x, ok := ast.Unparen(e).(*ast.Ident); ok && t.info.Uses[x] == v {
			found = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				is(l)
			}
		case *ast.IncDecStmt:
			is(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l != nil {
						is(l)
					}
				}
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				is(n.X)
			}
		}
		return !found
	})
	return found
}

// recvVar gives the receiver variable of the declaration of fn (the one
// that its body uses), or nil.
func (t *translator) recvVar(fn *types.Func) types.Object {
	fd := t.declOf(fn)
	if fd == nil || fd.Recv == nil || len(fd.Recv.List) != 1 || len(fd.Recv.List[0].Names) != 1 {
		return nil
	}
	return t.info.Defs[fd.Recv.List[0].Names[0]]
}

// errorHook is fmtHook for a value of static type error that shrinkArg
// gives: fmt calls Format, or GoString for %#v, or else Error, of the
// dynamic value, which can be of each type of the program that implements
// error (an error of the standard library calls the Error methods of the
// errors that it wraps, which are among these). The calls go down the
// error (fmtShrink).
func (t *translator) errorHook(errType *types.Interface) (string, types.Type) {
	for _, m := range t.methodTypes() {
		if !m.implements(errType) {
			continue
		}
		t.fmtShrink = true
		h := t.fmtHook(m.ty)
		t.fmtShrink = false
		if h != "" {
			return h, m.ty
		}
	}
	inside := t.errorInside()
	for _, l := range t.depLocalTypes() {
		if l.hook.name != "" && l.implements(errType) {
			t.fmtWhy = l.hook.why
			return l.hook.name, l.hook.holder
		}
		// Its Error can print a value that its package does not see (issue
		// #878). The calls still go down the error.
		if l.implements(errType) {
			t.fmtShrink = true
			why := inside(&l)
			t.fmtShrink = false
			if why != "" {
				t.fmtWhy = "Error method that is not pure: " + why
				return "Error", l.ty
			}
		}
	}
	return "", nil
}

// funcLabel names a function or a method of the package for a message:
// f, T.M or (*T).M.
func (t *translator) funcLabel(fn *types.Func) string {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return fn.Name()
	}
	r := types.TypeString(sig.Recv().Type(), t.qualifier)
	if _, isPtr := sig.Recv().Type().(*types.Pointer); isPtr {
		r = "(" + r + ")"
	}
	return r + "." + fn.Name()
}

func (t *translator) bodyImpurity(fn *types.Func) string {
	if p := fn.Pkg(); p != nil && p != t.pkg && !isStdPath(p.Path()) {
		// A method of another package of the program: as the analysis of its
		// own package decides it (issue #731).
		return t.depModelOf(fn).fmtImpurity(fn)
	}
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
			reason = why + " (" + filepath.Base(pos.Filename) + ":" + strconv.Itoa(pos.Line) + ")"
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
	// &sb of a local strings.Builder only as the writer of fmt.Fprint*:
	// anywhere else it can alias the builder (an io.Writer, a slice), and
	// countingLoop does not follow aliases.
	fprintDst := map[ast.Node]bool{}
	// The names of the functions that are called: a function anywhere else
	// is a value, which a conversion can make a method of a type of the
	// standard library (http.HandlerFunc, expvar.Func) that fmt or an
	// interface calls (issue #787).
	called := map[*ast.Ident]bool{}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			f := ast.Unparen(c.Fun)
			switch x := f.(type) {
			case *ast.IndexExpr:
				f = ast.Unparen(x.X)
			case *ast.IndexListExpr:
				f = ast.Unparen(x.X)
			}
			switch x := f.(type) {
			case *ast.Ident:
				called[x] = true
			case *ast.SelectorExpr:
				called[x.Sel] = true
			}
		}
		if c, ok := n.(*ast.CallExpr); ok && len(c.Args) > 0 {
			if fn := t.callee(c); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "fmt" {
				switch fn.Name() {
				case "Fprint", "Fprintf", "Fprintln":
					if u, ok := ast.Unparen(c.Args[0]).(*ast.UnaryExpr); ok && u.Op == token.AND {
						fprintDst[u] = true
					}
				}
			}
		}
		return true
	})
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if reason != "" {
			return false
		}
		// An unsafe.Pointer can point anywhere: a read through it can be a
		// fault, a fatal error that fmt does not recover.
		if e, ok := n.(ast.Expr); ok {
			if tv, ok := t.info.Types[e]; ok && tv.Type != nil {
				if b, ok := tv.Type.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer {
					return fail(n, "it uses an unsafe.Pointer, which can point to memory that a read faults on (a fatal error that fmt does not recover)")
				}
			}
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
				// &T{…} is new memory; &sb of a local strings.Builder only as
				// the writer of fmt.Fprint* (fprintDst).
				if _, ok := ast.Unparen(n.X).(*ast.CompositeLit); !ok && !(fprintDst[n] && t.localBuilder(n.X, isLocal)) {
					return fail(n, "it takes an address")
				}
			}
		case *ast.BranchStmt:
			if n.Tok == token.GOTO {
				return fail(n, "it has a goto, which can loop forever")
			}
		case *ast.ForStmt:
			if !t.countingLoop(n) {
				return fail(n, "it has a for loop that need not end (only a range, or for i := a; i < b; i++ where b reads only variables of plain value types and not i, and the body does not change i or a variable of b: no assignment, ++, -- or & of it, and no method call on it)")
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
			if tv, ok := t.info.Types[n.X]; !ok || !finiteRange(tv.Type) {
				return fail(n, "it ranges over a channel, a function or a type parameter (only a slice, an array, a string, a map or an integer)")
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
				if v.Pkg() != t.pkg {
					return fail(n, "it reads the variable "+n.Name+" of another package")
				}
				if why := t.varWrite(v); why != "" {
					return fail(n, "it reads the variable "+n.Name+" of a package, which can change: "+why)
				}
			}
			if _, ok := t.info.Uses[n].(*types.Func); ok && !called[n] {
				return fail(n, "it uses the function "+n.Name+" as a value")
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
		case *ast.ValueSpec:
			if n.Type != nil {
				if tv, ok := t.info.Types[n.Type]; ok && !isStringsBuilder(tv.Type) && holdsStdTypeWithMethods(tv.Type) {
					return fail(n, "it declares a variable of "+types.TypeString(tv.Type, t.qualifier)+", a type of the standard library whose methods an interface can call (only a variable declared as var sb strings.Builder)")
				}
			}
		case *ast.CompositeLit:
			if tv, ok := t.info.Types[n]; ok && holdsStdTypeWithMethods(tv.Type) {
				return fail(n, "it makes a value of "+types.TypeString(tv.Type, t.qualifier)+", a type of the standard library whose methods an interface can call (only a variable declared as var sb strings.Builder)")
			}
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) == 1 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "new" {
					if tv, ok := t.info.Types[n.Args[0]]; ok && holdsStdTypeWithMethods(tv.Type) {
						return fail(n, "it makes a value of "+types.TypeString(tv.Type, t.qualifier)+", a type of the standard library whose methods an interface can call (only a variable declared as var sb strings.Builder)")
					}
				}
			}
			if why := t.callImpurity(n, isLocal); why != "" {
				return fail(n, why)
			}
		}
		return true
	})
	return reason
}

// holdsStdTypeWithMethods tells if ty is, or is an unnamed array, slice,
// map, channel, pointer or struct type that holds, a type of
// stdTypeWithMethods ([]http.HandlerFunc{…}, struct{ W io.Writer }{…} is
// an interface, not such a type). A named type of the program is not
// followed: a field of it is reached by a selector, and a method of the
// standard library or of an interface other than Error is not pure.
func holdsStdTypeWithMethods(ty types.Type) bool {
	if stdTypeWithMethods(ty) {
		return true
	}
	if _, named := types.Unalias(ty).(*types.Named); named {
		return false
	}
	switch u := types.Unalias(ty).(type) {
	case *types.Array:
		return holdsStdTypeWithMethods(u.Elem())
	case *types.Slice:
		return holdsStdTypeWithMethods(u.Elem())
	case *types.Map:
		return holdsStdTypeWithMethods(u.Key()) || holdsStdTypeWithMethods(u.Elem())
	case *types.Chan:
		return holdsStdTypeWithMethods(u.Elem())
	case *types.Pointer:
		return holdsStdTypeWithMethods(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsStdTypeWithMethods(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// stdTypeWithMethods tells if ty is a named type of a package that is not
// of the program, whose value or pointer has methods: an interface method
// call in a pure method could run them (interfaceImpurity checks only the
// types of the program).
func stdTypeWithMethods(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()) {
		return false
	}
	return types.NewMethodSet(types.NewPointer(n)).Len() > 0
}

// callImpurity tells why a call is not allowed in a pure method, or "".
func (t *translator) callImpurity(c *ast.CallExpr, isLocal func(types.Object) bool) string {
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		// A conversion; to a type of the standard library with methods
		// (http.HandlerFunc(f)), an interface call can run its methods.
		if stdTypeWithMethods(tv.Type) && !isStringsBuilder(tv.Type) {
			return "it converts a value to " + types.TypeString(tv.Type, t.qualifier) + ", a type of the standard library whose methods an interface can call"
		}
		return ""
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
				// A value of the standard library can implement the
				// interface, and interfaceImpurity sees only the types of
				// the program (issue #787): only Error() string, whose
				// implementations in the standard library read their
				// error and call Error of the errors that it wraps.
				if m, ok := s.Obj().(*types.Func); !ok || !isErrorMethod(m) {
					return "it calls the method " + sel.Sel.Name + " of an interface, which a value of the standard library can implement (only Error() of an interface is pure)"
				}
				if t.fmtNoIface {
					return "it calls the method " + sel.Sel.Name + " of an interface, in a package that does not see all the types that can implement it"
				}
				shrink := sel.Sel.Name == "Error" && t.shrinkArg(sel.X)
				t.fmtShrink = shrink
				why := t.interfaceImpurity(s.Recv(), iface, sel.Sel.Name)
				t.fmtShrink = false
				return why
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
			return "it calls " + t.funcLabel(fn) + ", which is not pure: " + why
		}
		return ""
	}
	if sig.Recv() == nil {
		if pureStdFuncs[path+"."+fn.Name()] {
			return ""
		}
		if path == "fmt" {
			ok := false
			switch fn.Name() {
			case "Sprint", "Sprintf", "Sprintln", "Errorf":
				ok = true
			case "Fprint", "Fprintf", "Fprintln":
				if len(c.Args) > 0 {
					if u, isAddr := ast.Unparen(c.Args[0]).(*ast.UnaryExpr); isAddr && u.Op == token.AND && t.localBuilder(u.X, isLocal) {
						ok = true
					}
				}
			}
			if ok {
				if t.fmtNoIface {
					// fmt calls the methods of a value in an interface.
					for _, a := range c.Args {
						if at := t.info.Types[a].Type; at != nil && opensType(at, map[types.Type]bool{}) {
							return "it calls fmt." + fn.Name() + " with an argument of type " + types.TypeString(at, t.qualifier) + ", which can hold a value of a type that its package does not see"
						}
					}
				}
				// fmt calls the methods of the arguments: the same rule as
				// for any print call, and a method that is being decided
				// is a recursion (impurity).
				hookOf := func(a ast.Expr, at types.Type) (string, types.Type) {
					if t.shrinkArg(a) {
						return t.errorHook(at.Underlying().(*types.Interface))
					}
					return t.fmtHookOf(at, map[types.Type]bool{})
				}
				if _, at, h, holder := t.fmtCallHook(c, fn, hookOf); h != "" {
					return "it calls fmt." + fn.Name() + " with an argument of type " + types.TypeString(at, t.qualifier) + ", which fmt can print with the " + h + " method of " + types.TypeString(holder, t.qualifier) + ": " + t.fmtHookWhat(h)
				}
				return ""
			}
		}
		return "it calls " + path + "." + fn.Name() + ", which is not in the list of functions of the standard library that are pure (pureStdFuncs)"
	}
	// A method of a local strings.Builder: it writes only the builder
	// (Write reads its argument).
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && path == "strings" && t.localBuilder(sel.X, isLocal) {
		return ""
	}
	if path == "strings" {
		// strings.Reader and the like keep state.
		return "it calls a method of " + path
	}
	return "it calls a method of " + path + " (or of a package whose body is not known)"
}

// pureStdFuncs is the functions of the standard library that a pure method
// can call, by name (issue #769): each takes only strings, numbers, bools
// and runes, so it cannot write memory of the caller, call a function value
// or a method of an argument; it reads no variable that the program can
// change; it ends; and a panic of it (strings.Repeat with a negative count)
// is recovered by fmt. strings.Join, the []byte functions of unicode/utf8
// that only read, and errors.Join (it copies its arguments and calls no
// method of them) take a slice too. TestPureStdFuncs checks the signatures.
// Not here: functions that take a function (strings.Map, FieldsFunc,
// IndexFunc, TrimFunc, ...), that write a slice (utf8.EncodeRune,
// AppendRune, strconv.Append*), that call methods of an error (errors.Is,
// As, Unwrap; As also writes its target), that read a table that a pointer
// gives (unicode.Is, In, IsOneOf, ToUpperSpecial) and those that give an
// iterator or a type whose methods are not here (strings.Lines, SplitSeq,
// FieldsSeq, NewReader, NewReplacer).
var pureStdFuncs = map[string]bool{}

// pureStdReads is the functions of pureStdFuncs that take a slice: they
// only read it.
var pureStdReads = map[string]bool{
	"strings.Join": true, "errors.Join": true,
	"unicode/utf8.DecodeLastRune": true, "unicode/utf8.DecodeRune": true, "unicode/utf8.FullRune": true,
	"unicode/utf8.RuneCount": true, "unicode/utf8.Valid": true,
}

func init() {
	for pkg, names := range map[string][]string{
		"strings": {"Clone", "Compare", "Contains", "ContainsAny", "ContainsRune", "Count", "Cut", "CutPrefix", "CutSuffix",
			"EqualFold", "Fields", "HasPrefix", "HasSuffix", "Index", "IndexAny", "IndexByte", "IndexRune", "Join",
			"LastIndex", "LastIndexAny", "LastIndexByte", "Repeat", "Replace", "ReplaceAll", "Split", "SplitAfter",
			"SplitAfterN", "SplitN", "Title", "ToLower", "ToTitle", "ToUpper", "ToValidUTF8", "Trim", "TrimLeft",
			"TrimPrefix", "TrimRight", "TrimSpace", "TrimSuffix"},
		"strconv": {"Atoi", "CanBackquote", "FormatBool", "FormatComplex", "FormatFloat", "FormatInt", "FormatUint",
			"IsGraphic", "IsPrint", "Itoa", "ParseBool", "ParseComplex", "ParseFloat", "ParseInt", "ParseUint", "Quote",
			"QuoteRune", "QuoteRuneToASCII", "QuoteRuneToGraphic", "QuoteToASCII", "QuoteToGraphic", "QuotedPrefix",
			"Unquote", "UnquoteChar"},
		"unicode": {"IsControl", "IsDigit", "IsGraphic", "IsLetter", "IsLower", "IsMark", "IsNumber", "IsPrint",
			"IsPunct", "IsSpace", "IsSymbol", "IsTitle", "IsUpper", "SimpleFold", "To", "ToLower", "ToTitle", "ToUpper"},
		"unicode/utf8": {"DecodeLastRune", "DecodeLastRuneInString", "DecodeRune", "DecodeRuneInString", "FullRune",
			"FullRuneInString", "RuneCount", "RuneCountInString", "RuneLen", "RuneStart", "Valid", "ValidRune", "ValidString"},
		"math": {"Abs", "Acos", "Acosh", "Asin", "Asinh", "Atan", "Atan2", "Atanh", "Cbrt", "Ceil", "Copysign", "Cos",
			"Cosh", "Dim", "Erf", "Erfc", "Erfcinv", "Erfinv", "Exp", "Exp2", "Expm1", "FMA", "Float32bits",
			"Float32frombits", "Float64bits", "Float64frombits", "Floor", "Frexp", "Gamma", "Hypot", "Ilogb", "Inf",
			"IsInf", "IsNaN", "J0", "J1", "Jn", "Ldexp", "Lgamma", "Log", "Log10", "Log1p", "Log2", "Logb", "Max", "Min",
			"Mod", "Modf", "NaN", "Nextafter", "Nextafter32", "Pow", "Pow10", "Remainder", "Round", "RoundToEven",
			"Signbit", "Sin", "Sincos", "Sinh", "Sqrt", "Tan", "Tanh", "Trunc", "Y0", "Y1", "Yn"},
		"errors": {"New", "Join"},
	} {
		for _, n := range names {
			pureStdFuncs[pkg+"."+n] = true
		}
	}
}

// finiteRange tells if a range over a value of type ty ends by itself: a
// slice, an array, a pointer to an array, a string, a map or an integer
// (not a channel or a function, which can go on forever, and not a type
// parameter, which can be either).
func finiteRange(ty types.Type) bool {
	if isTypeParam(ty) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsString) != 0
	case *types.Slice, *types.Array, *types.Map:
		return true
	case *types.Pointer:
		_, ok := u.Elem().Underlying().(*types.Array)
		return ok
	}
	return false
}

// countingLoop tells if a for loop ends by itself: for i := a; i < b; i++
// (or i > b; i--) with an integer i, where b reads only variables of plain
// value types (plainBoundVar: no other name can change them, since a pure
// method writes no element, field or memory behind a pointer), the body
// does not change i or a variable that b reads (an assignment, ++, --, a range with =, &x, or a
// method call x.M(…), which can write a local strings.Builder), and b does
// not read i. i grows and is less than b
// until the loop ends, so it does not overflow. A pure method writes no
// memory, so b has the same value in each pass.
func (t *translator) countingLoop(fs *ast.ForStmt) bool {
	init, ok := fs.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
		return false
	}
	id, ok := init.Lhs[0].(*ast.Ident)
	if !ok {
		return false
	}
	iv := t.info.Defs[id]
	if iv == nil {
		return false
	}
	if b, ok := iv.Type().Underlying().(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
		return false
	}
	cond, ok := ast.Unparen(fs.Cond).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	post, ok := fs.Post.(*ast.IncDecStmt)
	if !ok {
		return false
	}
	if !((cond.Op == token.LSS && post.Tok == token.INC) || (cond.Op == token.GTR && post.Tok == token.DEC)) {
		return false
	}
	isI := func(e ast.Expr) bool {
		x, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.Uses[x] == iv
	}
	if !isI(cond.X) || !isI(post.X) {
		return false
	}
	// The variables that the bound reads; it must not read i.
	bound := map[types.Object]bool{iv: true}
	aliased := false
	ast.Inspect(cond.Y, func(n ast.Node) bool {
		if x, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Uses[x].(*types.Var); ok {
				bound[v] = true
				if !plainBoundVar(v.Type()) {
					aliased = true
				}
			}
		}
		return true
	})
	readsI := false
	ast.Inspect(cond.Y, func(n ast.Node) bool {
		if x, ok := n.(*ast.Ident); ok && t.info.Uses[x] == iv {
			readsI = true
		}
		return true
	})
	if readsI {
		return false
	}
	// A variable of the bound that another name can change (an interface,
	// a pointer, a strings.Builder that an io.Writer holds): no.
	if aliased {
		return false
	}
	// The body assigns none of them.
	assigns := false
	assigned := func(e ast.Expr) {
		if x, ok := ast.Unparen(e).(*ast.Ident); ok && bound[t.info.Uses[x]] {
			assigns = true
		}
	}
	ast.Inspect(fs.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				assigned(l) // a new variable of := is in Defs, not Uses
			}
		case *ast.IncDecStmt:
			assigned(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l != nil {
						assigned(l)
					}
				}
			}
		case *ast.UnaryExpr:
			// &sb: fmt.Fprint* writes the builder.
			if n.Op == token.AND {
				assigned(n.X)
			}
		case *ast.CallExpr:
			// sb.WriteString(…): a method can change the variable.
			if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok {
				assigned(sel.X)
			}
		}
		return !assigns
	})
	return !assigns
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
	for _, m := range t.methodTypes() {
		// A generic type by its origin (issue #659): impurity is of the
		// origin of a method.
		if !m.implements(iface) {
			continue
		}
		obj, _, _ := types.LookupFieldOrMethod(m.ty, true, t.pkg, name)
		if fn, ok := obj.(*types.Func); ok {
			if why := t.textImpurity(m.ty, fn); why != "" {
				return "it calls " + name + " of an interface, and " + types.TypeString(m.ty, t.qualifier) + " has one that is not pure: " + why
			}
		}
	}
	// The types that this package does not see (issue #856). Only Error()
	// string of an interface gets here.
	inside := t.errorInside()
	for _, l := range t.depLocalTypes() {
		if !l.implements(iface) {
			continue
		}
		why := l.errWhy
		if why == "" {
			why = inside(&l)
		}
		if why != "" {
			return "it calls " + name + " of an interface, and " + types.TypeString(l.ty, t.qualifier) + " has one that is not pure: " + why
		}
	}
	return ""
}

// errorInside gives a function that tells why the method Error() string of l, a type of a
// dependency, is not pure for a value with a type of this package in one of
// its interfaces, or "" if it is, or if l has none. The rule in the package of
// l does not see such a type (issue #870). The types of the dependencies are in
// depLocalTypes, with what their package knows of their methods. The calls of
// the function share one walk: what one of them passed has no such type, so the
// next ones need not follow it again. A caller stops at the first reason.
func (t *translator) errorInside() func(l *localType) string {
	var hook string
	var holder types.Type
	w := t.insideWalk(&hook, &holder)
	return func(l *localType) string {
		if !l.methods["Error"] || !t.fmtReachInside(l, w) {
			return ""
		}
		return "it can hold a value of type " + types.TypeString(holder, t.qualifier) + ", which can have an effect: " + t.found(hook, holder).why
	}
}

// insideWalk is hookWalk for the values inside a type of a dependency. The
// bodies of the methods of a dependency are not known here, so what its own
// package knows of a type (depLocalTypes) decides for it, also where the walk
// gets to it with no interface: a field or an element of a type of this
// package (issue #887).
func (t *translator) insideWalk(hook *string, holder *types.Type) *fmtWalk {
	w := t.hookWalk(false, map[types.Type]bool{}, hook, holder)
	visit := w.visit
	w.visit = func(ty types.Type) bool {
		if t.ofDependency(ty) {
			if l := t.depLocalType(ty); l != nil {
				return w.local(l) || t.fmtReachInside(l, w)
			}
		}
		return visit(ty)
	}
	return w
}

// depLocalType gives the type of depLocalTypes for ty, a named type of a
// dependency or a pointer to one: that of its origin for an instance of a
// generic type. It gives nil if its package is not known.
func (t *translator) depLocalType(ty types.Type) *localType {
	named := func(ty types.Type) (o *types.TypeName, isPtr bool) {
		p, isPtr := types.Unalias(ty).(*types.Pointer)
		if isPtr {
			ty = types.Unalias(p.Elem())
		}
		if n, ok := types.Unalias(ty).(*types.Named); ok {
			o = n.Obj()
		}
		return o, isPtr
	}
	o, isPtr := named(ty)
	ls := t.depLocalTypes()
	for i := range ls {
		// The types are of two type checks: the names decide. The type of
		// unknownLocalTypes has no scope, so it is not the type.
		q, ptr := named(ls[i].ty)
		if q != nil && ptr == isPtr && q.Name() == o.Name() && q.Pkg().Path() == o.Pkg().Path() && q.Parent() == q.Pkg().Scope() {
			return &ls[i]
		}
	}
	return nil
}

// ofDependency tells if ty is a named type of another package, or a pointer to
// one.
func (t *translator) ofDependency(ty types.Type) bool {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != t.pkg
}

// errorPurity gives why the method Error() string of ty is not pure, or "" if
// it is, or if ty has none.
func (t *translator) errorPurity(ty types.Type) string {
	ms := types.NewMethodSet(ty)
	for i := 0; i < ms.Len(); i++ {
		if fn, ok := ms.At(i).Obj().(*types.Func); ok && isErrorMethod(fn) {
			return t.textImpurity(ty, fn)
		}
	}
	return ""
}

// errorDropped tells if the model does not have m as an error type: it is
// generic, local to a function or has no name, or the model leaves it out. A
// value of such a type can come from a function with //lean:trusted.
func (t *translator) errorDropped(m methodType) bool {
	if m.named == nil || t.scope == nil {
		return true
	}
	tn := t.errTypeOf(m.ty)
	return tn == nil || tn.Parent() != t.pkg.Scope() || t.scope.why[tn] != "" || t.errTypeProblem(tn) != ""
}

// errorCallEffect gives why a call of Error() of an error can have an effect
// that the model drops (issue #859), or "" if it cannot. The model reads the
// text of the error (Err.error). For an error type that it has, it runs the
// Error method, and an effect of that one does not translate; it knows
// nothing of the other error types of the program (errorDropped).
func (t *translator) errorCallEffect() string {
	if t.errCallEffect != nil {
		return *t.errCallEffect
	}
	effect := func() string {
		for _, m := range t.methodTypes() {
			if m.named != nil && m.named.Obj().Pkg() != t.pkg || !m.implements(errorIface()) {
				continue // of another package: depLocalTypes has it
			}
			if why := t.errorPurity(m.ty); why != "" && t.errorDropped(m) {
				return types.TypeString(m.ty, t.qualifier) + ": " + why
			}
			if why := t.errorPanic(m.ty); why != "" {
				return types.TypeString(m.ty, t.qualifier) + ": " + why
			}
		}
		inside := t.errorInside()
		for _, l := range t.depLocalTypes() {
			if l.methods["Error"] && l.panic.name == "Error" {
				return types.TypeString(l.ty, t.qualifier) + ": " + l.panic.why
			}
			if l.errWhy != "" && l.errDropped {
				return types.TypeString(l.ty, t.qualifier) + ": " + l.errWhy
			}
			// Also if the model has l: it does not know the type inside.
			if why := inside(&l); why != "" {
				return types.TypeString(l.ty, t.qualifier) + ": " + why
			}
		}
		return ""
	}()
	t.errCallEffect = &effect
	return effect
}

// plainBoundVar tells if a variable of type ty can change only by an
// assignment to its name in a pure method: no interface, pointer, chan,
// func or strings.Builder (whose methods write it), also inside
// a struct or an array.
func plainBoundVar(ty types.Type) bool {
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "strings" && n.Obj().Name() == "Builder" {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return plainBoundVar(u.Elem())
	case *types.Slice:
		// Its length changes only by an assignment (append is not pure).
		return plainBoundVar(u.Elem())
	case *types.Map:
		return plainBoundVar(u.Key()) && plainBoundVar(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !plainBoundVar(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func isStringsBuilder(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "strings" && n.Obj().Name() == "Builder"
}

// depTextMethods gives what f says of each String and Error method of the named
// types of the package, by funcKey, or nil if f fails: the reader then takes
// each method as one that f says no to.
func (t *translator) depTextMethods(f func(*types.Func) string) (out map[string]string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	out = map[string]string{}
	for _, name := range t.pkg.Scope().Names() {
		// An alias is not a declaration of methods: its type can be one of
		// another package, with the name of a type of this one.
		tn, ok := t.pkg.Scope().Lookup(name).(*types.TypeName)
		if !ok || tn.IsAlias() {
			continue
		}
		if n, ok := tn.Type().(*types.Named); ok {
			for i := 0; i < n.NumMethods(); i++ {
				if fn := n.Method(i); fn.Name() == "String" || fn.Name() == "Error" {
					out[funcKey(fn)] = f(fn)
				}
			}
		}
	}
	return out
}

// asDep makes the purity rule the one for the packages that import this one
// (fmtNoIface), without the results of the guard of this package, until the
// function that it gives runs.
func (t *translator) asDep() func() {
	pure, stack, shrink, noIface := t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtNoIface
	t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtNoIface = nil, nil, false, true
	return func() { t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtNoIface = pure, stack, shrink, noIface }
}

// depPurity decides, for the packages that import this one, whether each
// String and Error method of its named types is pure (issue #731), by
// funcKey: "" or the reason. An importer can put a value of a type that this
// package does not see in an interface, so the rule is the stricter one of
// fmtNoIface. The types of findLocalTypes keep the rule of this package: the
// importer itself follows the interfaces inside them (fmtReachInside).
func (t *translator) depPurity() map[string]string {
	defer t.asDep()()
	return t.depTextMethods(t.impurity)
}

// fmtImpurity gives why fn, a String or Error method of the package of m,
// is not pure, or "" if it is. The source of the method decides, also if the
// model does not have the method or its package: a print call does not run it.
// It fails closed: a method that depPurity did not decide is not pure.
func (m *depModel) fmtImpurity(fn *types.Func) string {
	why, ok := m.impure[funcKey(fn)]
	if !ok {
		why = "package " + fn.Pkg().Path() + " does not say if it is pure"
		if m.err != nil && m.err != errOtherModule {
			first, _, _ := strings.Cut(m.err.Error(), "\n")
			why += " (" + first + ")"
		}
	}
	return why
}
