package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

// Function literals and function values.
//
// A function value is a Lean function from the parameters to GoM of the
// results (see funcType). A function literal captures a variable by its
// value in the model: Lean has no variable that two functions share. This is
// the same as Go if no code changes the variable while the function literal
// can still run, so go2lean permits a function literal that
//
//   - does not change a variable of the code around it (see checkClosure), and
//   - uses only variables that the code around it does not change after the
//     function literal is made (a change that comes later in the text, or in
//     the same loop, is not permitted).
//
// Go 1.22 makes a new variable for each iteration of a loop for the
// variables that the loop declares, so a function literal in the loop body
// can use them.
//
// A function value never changes its arguments: the translator rejects a
// function literal that writes a parameter that is a slice, a map or a
// pointer, and a named function that does (it has in-out parameters).

// elemSub is the substitution of sort.Slice: in its less function, a[i] and
// a[j] are the two elements x and y (see lessLit).
type elemSub struct {
	slice types.Object
	idx   [2]types.Object
	names [2]string
}

// funcLit translates a function literal to a Lean function.
func (f *funcCtx) funcLit(lit *ast.FuncLit, sub *elemSub) val {
	t := f.t
	sig, ok := t.info.Types[lit].Type.(*types.Signature)
	if !ok {
		return val{s: t.unsupported(lit, "this function literal")}
	}
	if sig.Results().Len() > 0 && sig.Results().At(0).Name() != "" {
		return val{s: t.unsupported(lit, "a function literal with named results")}
	}
	f.checkClosure(lit, sub)
	var params []*types.Var
	for i := 0; i < sig.Params().Len(); i++ {
		params = append(params, sig.Params().At(i))
	}
	f.checkParamWrites(lit.Body, params)

	child := &funcCtx{
		t:          t,
		fd:         f.fd,
		lit:        lit,
		sig:        sig,
		names:      f.names,
		usedNames:  f.usedNames,
		mut:        f.mut,
		paramNames: map[types.Object]string{},
		elemSub:    sub,
		recOwn:     f.recOwn,
	}
	var binders []string
	if sub != nil {
		for i := range sub.names {
			binders = append(binders, fmt.Sprintf("(%s : %s)", sub.names[i], t.leanType(f.elemType(sub), lit)))
		}
	} else {
		for i := 0; i < sig.Params().Len(); i++ {
			p := sig.Params().At(i)
			n := child.declare(p, p.Name(), i)
			child.paramNames[p] = n
			binders = append(binders, fmt.Sprintf("(%s : %s)", n, t.leanType(p.Type(), lit)))
		}
		if len(binders) == 0 {
			binders = []string{"(_ : Unit)"}
		}
	}
	ind := f.curInd + 2
	// A parameter that the body changes gets a mutable copy.
	if sub == nil {
		for i := 0; i < sig.Params().Len(); i++ {
			p := sig.Params().At(i)
			if f.mut[p] {
				n := child.declare(p, p.Name(), i)
				child.line(ind, fmt.Sprintf("let mut %s := %s", n, child.paramNames[p]))
			}
		}
	}
	resType := t.leanType(sig.Results(), lit)
	if returnInLoop(lit.Body) && !hasDefer(lit.Body) {
		child.retVar = child.tmp("ret")
		child.line(ind, fmt.Sprintf("let mut %s : Option %s := none", child.retVar, atom(resType)))
	}
	child.curInd = ind
	child.block(lit.Body.List, ind)
	if sig.Results().Len() == 0 && !terminates(lit.Body.List) {
		child.runDeferred(ind)
	}
	switch {
	case sig.Results().Len() == 0:
		child.line(ind, "pure ()")
	case !terminates(lit.Body.List):
		child.line(ind, `throw (.panic "unreachable")`)
	}
	body := strings.TrimRight(child.b.String(), "\n")
	return val{s: "(fun " + strings.Join(binders, " ") + " => do\n" + body + ")"}
}

// elemType gives the element type of the slice of a sort.Slice less function.
func (f *funcCtx) elemType(sub *elemSub) types.Type {
	return sub.slice.Type().Underlying().(*types.Slice).Elem()
}

// lessLit translates the less function of sort.Slice and sort.SliceStable.
// Go calls less(i, j) with two indexes, and less reads the slice that is
// sorted, which changes during the sort. The model sorts with a function of
// two elements. So less must read the slice only as a[i] and a[j], and
// use i and j for nothing else: then less(i, j) is a function of the two
// elements a[i] and a[j].
func (f *funcCtx) lessLit(a *ast.Ident, arg ast.Expr) string {
	t := f.t
	lit, ok := ast.Unparen(arg).(*ast.FuncLit)
	if !ok {
		return t.unsupported(arg, "sort.Slice with a less function that is not a function literal: the model needs to see that the function reads the slice only as a[i] and a[j]")
	}
	obj := t.info.Uses[a]
	if v, ok := obj.(*types.Var); !ok || v.IsField() {
		return t.unsupported(a, "sort.Slice of a slice that is not a variable")
	}
	return f.lessFunc(obj, a.Name, "the less function of sort.Slice", lit)
}

// lessFunc translates a less function lit of the slice obj (named name).
func (f *funcCtx) lessFunc(obj types.Object, name, who string, lit *ast.FuncLit) string {
	t := f.t
	var params []types.Object
	for _, fld := range lit.Type.Params.List {
		for _, n := range fld.Names {
			params = append(params, t.info.Defs[n])
		}
	}
	if len(params) != 2 || lit.Type.Params.NumFields() != 2 {
		return t.unsupported(lit, who+" needs two parameters i and j")
	}
	// a may appear only as a[i] or a[j], and i and j only so.
	okID := map[*ast.Ident]bool{}
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		ix, ok := n.(*ast.IndexExpr)
		if !ok {
			return true
		}
		x, isX := ast.Unparen(ix.X).(*ast.Ident)
		i, isI := ast.Unparen(ix.Index).(*ast.Ident)
		if isX && isI && t.info.Uses[x] == obj && params[0] != nil && params[1] != nil &&
			(t.info.Uses[i] == params[0] || t.info.Uses[i] == params[1]) {
			okID[x], okID[i] = true, true
		}
		return true
	})
	bad := false
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || okID[id] || bad {
			return true
		}
		u := t.info.Uses[id]
		if u != nil && (u == obj || u == params[0] || u == params[1]) {
			bad = true
			t.unsupported(id, who+" must read the slice only as "+name+"[i] and "+name+"[j], and use i and j for nothing else: the sort changes the slice while it calls less, and the model gives the function the two elements")
		}
		return true
	})
	if bad {
		return "sorry"
	}
	if params[0] == nil || params[1] == nil {
		// A blank parameter: the function does not read the slice.
		params = []types.Object{types.NewVar(token.NoPos, nil, "_", types.Typ[types.Int]), types.NewVar(token.NoPos, nil, "_", types.Typ[types.Int])}
	}
	sub := &elemSub{slice: obj, idx: [2]types.Object{params[0], params[1]}}
	sub.names[0] = f.tmp("x")
	sub.names[1] = f.tmp("y")
	return f.funcLit(lit, sub).s
}

// writeSite is a place where the code writes a variable.
type writeSite struct {
	obj   types.Object
	stmt  ast.Node   // the innermost statement of the write
	loops []ast.Node // the for and range statements that contain it
}

// rootObj gives the variable at the root of an assignment target.
func (t *translator) rootObj(e ast.Expr) types.Object {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			if o := t.info.Uses[x]; o != nil {
				return o
			}
			return t.info.Defs[x]
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// writesIn finds the places in root where a variable is written, as
// findMutable does: an assignment, ++ and --, delete, errors.As, and a call
// of a function that writes a slice or pointer argument.
func (t *translator) writesIn(root ast.Node) []writeSite {
	var out []writeSite
	var stack []ast.Node
	add := func(obj types.Object) {
		if obj == nil {
			return
		}
		w := writeSite{obj: obj}
		// The innermost statement.
		for i := len(stack) - 1; i >= 0; i-- {
			if _, ok := stack[i].(ast.Stmt); ok {
				w.stmt = stack[i]
				break
			}
		}
		for _, n := range stack {
			switch n.(type) {
			case *ast.ForStmt, *ast.RangeStmt:
				w.loops = append(w.loops, n)
			}
		}
		out = append(out, w)
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch s := n.(type) {
		case *ast.AssignStmt:
			for _, l := range s.Lhs {
				if s.Tok == token.DEFINE {
					// := writes a variable that is already declared in the scope.
					if id, ok := l.(*ast.Ident); ok && t.info.Defs[id] == nil {
						add(t.info.Uses[id])
					}
					continue
				}
				add(t.rootObj(l))
			}
		case *ast.IncDecStmt:
			add(t.rootObj(s.X))
		case *ast.RangeStmt:
			if s.Tok == token.ASSIGN {
				if s.Key != nil {
					add(t.rootObj(s.Key))
				}
				if s.Value != nil {
					add(t.rootObj(s.Value))
				}
			}
		case *ast.CallExpr:
			if id, ok := ast.Unparen(s.Fun).(*ast.Ident); ok && id.Name == "delete" && len(s.Args) > 0 {
				add(t.rootObj(s.Args[0]))
			}
			if isPkgFunc(t.info, s, "errors", "As") && len(s.Args) == 2 {
				if u, ok := ast.Unparen(s.Args[1]).(*ast.UnaryExpr); ok && u.Op == token.AND {
					add(t.rootObj(u.X))
				}
			}
			for _, a := range t.inoutArgs(s) {
				add(t.rootObj(a))
			}
			if place, _ := t.atomicHavoc(s); place != nil {
				add(t.rootObj(place)) // s.ready.Load() makes *s new (issue #152)
			}
		}
		return true
	})
	return out
}

// within tells if the position p is in the node n.
func within(n ast.Node, p token.Pos) bool { return n.Pos() <= p && p < n.End() }

// checkClosure rejects a function literal that the model cannot treat as a
// value: one that changes a variable that is not its own, one that uses a
// variable that changes after the literal is made, and one that returns
// memory that it shares (see the comment at the top of this file). sub is the
// substitution of sort.Slice, or nil: then the slice of sub is not captured.
func (f *funcCtx) checkClosure(lit *ast.FuncLit, sub *elemSub) {
	t := f.t
	sig := t.info.Types[lit].Type.(*types.Signature)
	own := func(o types.Object) bool { return o.Pos() >= lit.Pos() && o.Pos() < lit.End() }

	// Writes inside the literal.
	for _, w := range t.writesIn(lit.Body) {
		switch {
		case !own(w.obj):
			t.unsupported(w.stmt, "a function literal that changes the variable "+w.obj.Name()+
				" of the code around it: Go shares the variable, and the model gives the literal a copy (return the new value, or write the loop in the function)")
		case isParamOf(sig, w.obj) && isSharedType(w.obj.Type()):
			t.unsupported(w.stmt, "a function literal that changes its parameter "+w.obj.Name()+
				" (a slice, map or pointer): the caller would see the change, and the model gives the function a copy")
		}
	}

	// The variables that the literal uses from the code around it.
	captured := map[types.Object]ast.Node{}
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || own(v) || v.Parent() == t.pkg.Scope() {
			return true
		}
		if sub != nil && v == sub.slice {
			return true
		}
		if _, seen := captured[v]; !seen {
			captured[v] = id
		}
		return true
	})
	// A variable that changes after the literal is made: Go gives the new
	// value to the literal, and the model does not.
	var writes []writeSite
	if f.fd != nil { // nil: a literal in the initial value of a package variable
		writes = t.writesIn(f.fd.Body)
	}
	for v, at := range captured {
		if w := lateWrite(v, lit, writes); w != nil {
			t.unsupported(at, "the variable "+v.Name()+" is used by a function literal, and the code changes it after the literal is made (line "+
				fmt.Sprint(t.fset.Position(w.stmt.Pos()).Line)+"): Go gives the new value to the literal, and the model gives the old value")
		}
		f.checkLoopVar(v, at)
	}

	// A result that shares memory with the code around the literal.
	before := len(t.errs)
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			for _, r := range n.Results {
				id, ok := ast.Unparen(r).(*ast.Ident)
				if !ok {
					continue
				}
				v, ok := t.info.Uses[id].(*types.Var)
				if ok && isSharedType(v.Type()) && (!own(v) || isParamOf(sig, v)) {
					t.unsupported(r, "a function literal that returns a slice, map or pointer that it did not make: the result shares memory with it")
				}
			}
		}
		return true
	})
	if len(t.errs) == before {
		t.checkResultStorage(lit, sig, t.returnsShared(lit.Body, lit.Type, sig))
	}
}

// lateWrite gives a write of v that comes after the function value made at
// n: later in the text, or in a loop around n that does not declare v. A
// write in n itself is not one. It gives nil if there is none.
func lateWrite(v types.Object, n ast.Node, writes []writeSite) *writeSite {
	for i, w := range writes {
		if w.obj != v || (w.stmt != nil && within(n, w.stmt.Pos())) {
			continue
		}
		late := w.stmt != nil && w.stmt.End() > n.Pos()
		for _, l := range w.loops {
			if within(l, n.Pos()) && !within(l, v.Pos()) {
				late = true
			}
		}
		if late {
			return &writes[i]
		}
	}
	return nil
}

// methodValue translates a method value x.M (issue #91): a function that
// calls M on the value of x at the time the method value is made. Go
// copies x then, as the model does. go2lean permits a method of the
// package with a value receiver. A method with a pointer receiver would
// write through the pointer, and the model gives the function a copy. If
// the receiver has slices, maps or pointers in it, the function reads the
// memory behind them when it is called in Go, so the code must not change
// the variable of x after the method value is made (as for a variable
// that a function literal uses).
func (f *funcCtx) methodValue(e *ast.SelectorExpr, sel *types.Selection) string {
	t := f.t
	fn, ok := sel.Obj().(*types.Func)
	if !ok {
		return t.unsupported(e, "this selector")
	}
	sig := fn.Type().(*types.Signature)
	recv := sig.Recv().Type()
	switch {
	case fn.Pkg() != t.pkg:
		return t.unsupported(e, "a method of another package as a value")
	case types.IsInterface(recv):
		return t.unsupported(e, "a method of an interface as a value")
	case len(sel.Index()) > 1:
		return t.unsupported(e, "a promoted method as a value")
	case unnamedRecv(fn):
		return t.unsupported(e, "methods of types that have no name as values")
	}
	if _, ptr := recv.(*types.Pointer); ptr {
		return t.unsupported(e, "the method value "+types.ExprString(e)+" of a method with a pointer receiver: the method can change the value through the pointer, and the model gives the function a copy (use a function literal, or a value receiver)")
	}
	if named, ok := recv.(*types.Named); ok && named.TypeParams().Len() > 0 {
		return t.unsupported(e, "a method of a generic type as a value")
	}
	if len(t.inout[fn]) > 0 {
		return t.unsupported(e, "the method "+fn.Name()+" as a value: it writes its slice or pointer parameter, and a function value cannot write its arguments in the model")
	}
	if t.inputs[fn] {
		return t.unsupported(e, "the method "+fn.Name()+" as a value: it reads an input (the clock, a file, a reader, or s == nil for a slice s that can be empty), and a function value cannot read one in the model (issue #138)")
	}
	if _, ok := t.appendRet[fn]; ok {
		return t.unsupported(e, "the method "+fn.Name()+" as a value: its result can share memory with its slice argument")
	}
	if mayShare(recv) && f.fd != nil {
		if v := t.rootObj(e.X); v != nil {
			if w := lateWrite(v, e, t.writesIn(f.fd.Body)); w != nil {
				return t.unsupported(e, "the method value "+types.ExprString(e)+", and the code changes "+v.Name()+" after it is made (line "+
					fmt.Sprint(t.fset.Position(w.stmt.Pos()).Line)+"): in Go the method reads the memory of the slices, maps or pointers of its receiver when it is called, and the model reads it when the method value is made")
			}
			f.checkLoopVar(v, e)
		}
	}
	x := f.value(e.X)
	if _, isPtr := t.info.Types[e.X].Type.Underlying().(*types.Pointer); isPtr {
		// p.M with a value receiver copies *p.
		x = f.deref(x)
	}
	call := t.funcLeanName(fn) + " " + atom(x)
	if sig.Params().Len() == 0 && strings.Contains(x, "←") {
		// x runs an action (a read through a pointer, which panics if the
		// pointer is nil: Go panics when the method value is made, issue
		// #345). Lean lifts the action to the statement only outside a
		// binder, so the function takes the value as an argument.
		r := f.tmp("recv")
		return "((fun " + r + " => (fun (_ : Unit) => " + t.funcLeanName(fn) + " " + r + ")) " + atom(x) + ")"
	}
	if sig.Params().Len() == 0 {
		return "(fun (_ : Unit) => " + call + ")"
	}
	return "(" + call + ")"
}

// checkLoopVar rejects the use in a function literal of a variable that a
// loop declares, in a module that has Go before 1.22: there, all the
// iterations share the variable.
func (f *funcCtx) checkLoopVar(v types.Object, at ast.Node) {
	t := f.t
	if !t.sharedLoopVars(v.Pos()) {
		return
	}
	found := false
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch s := n.(type) {
		case *ast.ForStmt:
			if s.Init != nil && within(s.Init, v.Pos()) {
				found = true
			}
		case *ast.RangeStmt:
			if s.Tok == token.DEFINE && (within(s.Key, v.Pos()) || (s.Value != nil && within(s.Value, v.Pos()))) {
				found = true
			}
		}
		return !found
	})
	if found {
		t.unsupported(at, "a function literal that uses the loop variable "+v.Name()+" with Go before 1.22 (the go line of go.mod, or a //go:build line of the file): there, all the iterations share the variable (set go 1.22 or later)")
	}
}

// isParamOf tells if obj is a parameter of the signature.
func isParamOf(sig *types.Signature, obj types.Object) bool {
	for i := 0; i < sig.Params().Len(); i++ {
		if sig.Params().At(i) == obj {
			return true
		}
	}
	return false
}

// isSharedType tells if a value of the type is memory that other code can
// share: a slice, a map or a pointer.
func isSharedType(ty types.Type) bool {
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Pointer:
		return true
	}
	return false
}

// funcValueSig gives the signature of the function that a call calls, if the
// call is of a function value: a variable, a function literal, or the result
// of a call. Else it gives nil.
func (t *translator) funcValueSig(c *ast.CallExpr) *types.Signature {
	switch x := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		if _, ok := t.info.Uses[x].(*types.Var); !ok {
			return nil
		}
	case *ast.FuncLit, *ast.CallExpr:
	case *ast.SelectorExpr:
		// A field of a function type: s.f(x).
		if sel, ok := t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
			return nil
		}
	case *ast.IndexExpr:
		// An element of a slice or an array, or the value of a map:
		// fs[i](x), ops[name](x). Not an instance of a generic function.
		tv, ok := t.info.Types[x.X]
		if !ok || !tv.IsValue() {
			return nil
		}
		switch tv.Type.Underlying().(type) {
		case *types.Slice, *types.Array, *types.Map:
		default:
			return nil
		}
	default:
		return nil
	}
	tv, ok := t.info.Types[c.Fun]
	if !ok || !tv.IsValue() {
		return nil
	}
	sig, _ := tv.Type.Underlying().(*types.Signature)
	return sig
}

// funcValueCall translates a call of a function value.
func (f *funcCtx) funcValueCall(c *ast.CallExpr, sig *types.Signature) string {
	t := f.t
	if len(c.Args) == 1 {
		if tup, ok := t.info.Types[c.Args[0]].Type.(*types.Tuple); ok && tup.Len() > 1 {
			return t.unsupported(c, "f(g()) with a multi-value g")
		}
	}
	n := sig.Params().Len()
	if _, isLit := ast.Unparen(c.Fun).(*ast.FuncLit); isLit || n > 4 {
		// A literal is the function itself; a function of more than 4
		// parameters has no GoFunc.call.
		s := atom(f.funcRaw(c.Fun))
		if n == 0 {
			return s + " ()"
		}
		return s + f.callArgs(c, sig, nil)
	}
	// A call of nil panics (GoFunc.callN).
	s := "GoFunc.call" + strconv.Itoa(n) + " " + atom(f.value(c.Fun))
	if n == 0 {
		return s
	}
	return s + f.callArgs(c, sig, nil)
}

// funcRaw translates a Go expression of a function type to a Lean function,
// not an Option: a call of nil panics. A function literal, a function of the
// package and a method value are the function itself.
func (f *funcCtx) funcRaw(e ast.Expr) string {
	t := f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return f.funcLit(x, nil).s
	case *ast.Ident:
		if fn, ok := t.info.Uses[x].(*types.Func); ok {
			return f.funcRef(x, fn)
		}
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[x]; ok && sel.Kind() == types.MethodVal {
			return f.methodValue(x, sel)
		}
	}
	return "(GoFunc.get " + atom(f.value(e)) + ")"
}

// funcRef translates the name of a function of the package used as a value.
func (f *funcCtx) funcRef(id *ast.Ident, fn *types.Func) string {
	t := f.t
	sig := fn.Type().(*types.Signature)
	switch {
	case fn.Pkg() != t.pkg || sig.Recv() != nil:
		return t.unsupported(id, "a method or a function of another package as a value")
	case sig.TypeParams().Len() > 0:
		return t.unsupported(id, "a generic function as a value")
	case len(t.inout[fn]) > 0:
		return t.unsupported(id, "the function "+fn.Name()+" as a value: it writes its slice or pointer parameter, and a function value cannot write its arguments in the model")
	case t.inputs[fn]:
		return t.unsupported(id, "the function "+fn.Name()+" as a value: it reads an input (the clock, a file, a reader, or s == nil for a slice s that can be empty), and a function value cannot read one in the model (issue #138)")
	}
	if _, ok := t.appendRet[fn]; ok {
		return t.unsupported(id, "the function "+fn.Name()+" as a value: its result can share memory with its slice argument")
	}
	if unnamedRecv(fn) {
		return t.unsupported(id, "methods of types that have no name as values")
	}
	name := t.funcLeanName(fn)
	if sig.Params().Len() == 0 {
		return "(fun (_ : Unit) => " + name + ")"
	}
	return name
}
