package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// checkParamWrites rejects two uses of a parameter where the model and Go
// differ (issue #96).
//
// A parameter that the function writes (a pointer, a slice or a map: see
// findInOut) is in-out: the function gives its final value back, and the
// caller puts it in the place of the argument. If the function sets the
// parameter to another pointer, slice or map (p = q), Go writes the new
// memory, and the caller's memory keeps what the old value pointed to. The
// model gives the caller the value of the new memory. So an assignment to an
// in-out parameter is an error.
//
// A call that gets the address of the parameter can set it too: cut(&s) with
// *p = nil in cut, or s.Push(1) with a pointer receiver. So that is an error
// if the callee can replace the value (replacesPointee).
//
// A parameter that is a struct or an array is a copy in the model, and its
// writes are lost when the function returns. In Go the copy shares the
// memory of its slices, maps and pointers with the caller's value, so the
// caller sees a write through one of them (s.items[0] = 1). So such a write
// is an error. Borrows rooted at such a parameter are errors already
// (borrowOf). A bytes.Buffer or a strings.Builder value in such a parameter
// is the same: the copy shares the bytes of the buffer (issue #98).
//
// A local variable that is a struct or an array is the same if it is a copy
// of another value, or if a copy of it is made before the write: see
// localCopies (issue #98).
//
// body is the body of the function or of a function literal, and params are
// its parameters (with the receiver). A function literal is checked when it
// is translated (funcLit), so that a literal in the value of a variable of
// the package is checked too.
func (f *funcCtx) checkParamWrites(body *ast.BlockStmt, params []*types.Var) {
	if body == nil {
		return
	}
	t := f.t
	isParam := map[*types.Var]bool{}
	for _, p := range params {
		isParam[p] = true
	}
	inout := map[types.Object]bool{}
	for _, p := range f.inout {
		inout[p] = true
	}
	set := func(l, r ast.Expr) {
		id, ok := ast.Unparen(l).(*ast.Ident)
		if !ok {
			return
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || !inout[v] || isGlobalVar(v) { // an init function writes a variable of the package
			return
		}
		// a = append(a, x) and a = a[i:] on a parameter are errors of
		// their own (appendStmt, checkAliasing).
		switch x := ast.Unparen(r).(type) {
		case *ast.CallExpr:
			if t.isBuiltinAppend(x) && len(x.Args) > 0 && f.rootVar(x.Args[0]) == v {
				return
			}
		case *ast.SliceExpr:
			if f.rootVar(x.X) == v {
				return
			}
		}
		t.unsupportedShared(l, "an assignment to a pointer, slice or map parameter that the function writes: in Go the caller keeps its own value, and the model gives the caller the value of the new one (use a new variable)", f.ruleOfParamSet(v, r))
	}
	// Locals that are copies of struct or array values (issue #98).
	lc := f.localCopies(body, isParam)
	// write: a write to the place l, or, if through, to the memory of the
	// slice, map or pointer at l.
	write := func(l ast.Expr, through, buf bool) {
		v := f.rootVar(l)
		if v == nil || isRefType(v.Type()) || t.throughHeap(l) {
			return
		}
		if !through && t.sharedRoot(l) == nil {
			return // a write to the copy only: s.n = 1
		}
		if isParam[v] {
			if buf {
				t.unsupportedShared(l, "a write to a bytes.Buffer or a strings.Builder value in a parameter that is a struct or an array: in Go the copy shares its bytes with the caller's value, and the model writes a copy (use a pointer)", RuleSummary)
				return
			}
			t.unsupportedShared(l, "a write through a slice, a map or a pointer in a parameter that is a struct or an array: in Go the caller sees the write, and the model writes a copy (pass a pointer)", RuleSummary)
			return
		}
		lc.write(l, v, buf)
	}
	var lits int
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			if _, ok := stack[len(stack)-1].(*ast.FuncLit); ok {
				lits--
			}
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				var r ast.Expr
				if len(n.Lhs) == len(n.Rhs) {
					r = n.Rhs[i]
				}
				// In a function literal, the check of closures rejects
				// an assignment to a variable of the function around it.
				if lits == 0 && n.Tok == token.ASSIGN {
					set(l, r)
				}
				write(l, false, false)
			}
		case *ast.RangeStmt:
			if lits == 0 && n.Tok == token.ASSIGN {
				if n.Key != nil {
					set(n.Key, nil)
				}
				if n.Value != nil {
					set(n.Value, nil)
				}
			}
		case *ast.IncDecStmt:
			write(n.X, false, false)
		case *ast.CallExpr:
			if a := f.replacedArg(n, inout); a != nil {
				t.unsupportedShared(a, "a call that can set a pointer, slice or map parameter through its address: in Go the caller keeps its own value, and the model gives the caller the value of the new one (copy the parameter to a new variable, or return the new value)", RuleNotShared)
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "delete", "clear", "copy":
						write(n.Args[0], t.isSliceOrMap(n.Args[0]), false)
					}
				}
			}
			if op := t.stateWrite(n); op != nil && op.recv != nil {
				if op.typ != "Reader" {
					// A bytes.Buffer or a strings.Builder value in a struct
					// shares its bytes with the copies of the struct.
					_, path := t.placeRoot(op.recv)
					buf := !op.ptr && path && sharesBytes(op.typ)
					write(op.recv, op.ptr || buf || op.typ == "UrlValues", buf)
				}
				// r.Read(s.buf) writes the memory of s.buf, which the
				// copies of s share (issue #141).
				for _, a := range op.slices() {
					write(a, true, false)
				}
			} else {
				// A call that writes a place of a local copy, such as
				// fill(t.items), set(&t.inner) or it.Next() (issue #85).
				for _, a := range t.inoutArgs(n) {
					lc.callWrite(n, a)
				}
			}
		}
		return true
	})
	// Copies that share memory with the place they were copied from
	// (issue #100).
	f.t.checkMethodValues(lc.body)
	f.checkSharedCopies(lc)
	// Function values that live on (issue #91), in the body of the
	// function (a literal stores nothing that lives on).
	if f.fd != nil && body == f.fd.Body {
		f.checkFuncEscapes()
	}
}

// replacedArg gives the argument (or the receiver) of call that is the
// address of an in-out parameter whose value the callee can replace, or nil.
func (f *funcCtx) replacedArg(call *ast.CallExpr, inout map[types.Object]bool) ast.Expr {
	t := f.t
	callee := t.calledFunc(call)
	if callee == nil {
		return nil // a builtin, a conversion or a function value, which writes no argument
	}
	// param tells if e is an in-out parameter that is a slice, a map or a
	// pointer.
	param := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := t.info.Uses[id].(*types.Var)
		return ok && inout[v] && isRefType(v.Type())
	}
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
			_, ptrRecv := callee.Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer)
			_, ptrArg := t.typeOf(sel.X).Underlying().(*types.Pointer)
			if ptrRecv && !ptrArg && param(sel.X) && t.replacesPointee(callee, 0, nil) {
				return sel.X
			}
		}
	}
	for i, a := range args {
		if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND && param(u.X) && t.replacesPointee(callee, i, nil) {
			return a
		}
	}
	return nil
}

// paramKey is a parameter of a function by its index, the receiver first.
type paramKey struct {
	fn *types.Func
	i  int
}

// replacesPointee tells if fn can set *p, for its parameter p with the index
// i (the receiver is 0). It cannot if it uses p only to read *p or a part of
// it, to write a part of it ((*p)[0] = 1), and as the argument of functions
// that cannot. seen has the parameters on the way here.
func (t *translator) replacesPointee(fn *types.Func, i int, seen map[paramKey]bool) bool {
	fn = fn.Origin()
	key := paramKey{fn, i}
	if seen[key] {
		return false // the call that is on the way answers for it
	}
	if seen == nil {
		seen = map[paramKey]bool{}
	}
	seen[key] = true
	var fd *ast.FuncDecl
	for _, file := range t.files {
		for _, d := range file.Decls {
			if d, ok := d.(*ast.FuncDecl); ok && t.info.Defs[d.Name] == fn {
				fd = d
			}
		}
	}
	ps := allParams(fn.Type().(*types.Signature))
	if fd == nil || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || i >= len(ps) {
		return true // the code does not show it
	}
	replaces := false
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == types.Object(ps[i]) {
			replaces = replaces || t.replacingUse(stack, seen)
		}
		return true
	})
	return replaces
}

// replacingUse tells if a use of a pointer can set the place that it points
// to. stack has the nodes from the body of the function to the use.
func (t *translator) replacingUse(stack []ast.Node, seen map[paramKey]bool) bool {
	k := len(stack) - 1
	e := stack[k].(ast.Expr)
	// up goes to the parent, past parentheses.
	up := func() ast.Node {
		for k--; k >= 0; k-- {
			p, ok := stack[k].(*ast.ParenExpr)
			if !ok {
				return stack[k]
			}
			e = p
		}
		return nil
	}
	switch p := up().(type) {
	case *ast.StarExpr:
		// *p: a read, or a write of a part, if it is not all of a place
		// that the code sets, and no code takes its address.
		e = p
		switch q := up().(type) {
		case *ast.AssignStmt:
			for _, l := range q.Lhs {
				if l == e {
					return true
				}
			}
			return false
		case *ast.RangeStmt:
			return q.X != e
		case *ast.UnaryExpr:
			return q.Op == token.AND
		case *ast.IndexExpr, *ast.CallExpr, *ast.BinaryExpr, *ast.ReturnStmt, *ast.ValueSpec:
			return false
		case *ast.SelectorExpr:
			// (*p).M(): a method with a pointer receiver gets p.
			s := t.info.Selections[q]
			if s == nil || s.Kind() != types.MethodVal {
				return true
			}
			_, ptr := s.Obj().(*types.Func).Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer)
			return ptr
		}
		return true
	case *ast.BinaryExpr:
		return false // p == nil
	case *ast.SelectorExpr:
		s := t.info.Selections[p]
		if s == nil || s.Kind() != types.MethodVal || k == 0 {
			return true
		}
		e = p
		c, ok := up().(*ast.CallExpr)
		if !ok || c.Fun != e {
			return true
		}
		m := s.Obj().(*types.Func)
		r := m.Type().(*types.Signature).Recv()
		if _, ptr := r.Type().Underlying().(*types.Pointer); !ptr {
			return types.IsInterface(r.Type()) // a value method gets *p
		}
		return t.replacesPointee(m, 0, seen)
	case *ast.CallExpr:
		callee := t.calledFunc(p)
		if callee == nil {
			return true
		}
		shift := 0
		if sel, ok := ast.Unparen(p.Fun).(*ast.SelectorExpr); ok {
			// x.M(p): the receiver is parameter 0. It is an argument in
			// (*T).M(x, p).
			if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				shift = 1
			}
		}
		for j, a := range p.Args {
			if a == e {
				return t.replacesPointee(callee, j+shift, seen)
			}
		}
	}
	return true
}

// sharesBytes: a type with state whose value shares memory with its copies.
// A copy of a strings.Builder that is not empty panics when it is written.
func sharesBytes(typ string) bool {
	return typ == "Buffer" || typ == "Builder" || typ == "SyncMap"
}

// ruleOfParamSet is the rule for an assignment of r (nil if not known) to
// the in-out parameter v. A new value shares no memory with the caller: the
// translation, which would write back only the old value, is missing.
// Another place makes v name two places in turn.
func (f *funcCtx) ruleOfParamSet(v *types.Var, r ast.Expr) string {
	switch x := ast.Unparen(r).(type) {
	case *ast.CallExpr, *ast.CompositeLit:
		return RuleNotShared
	case *ast.UnaryExpr:
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return RuleNotShared
		}
	case *ast.Ident:
		if _, ok := f.t.info.Uses[x].(*types.Nil); ok {
			return RuleNotShared
		}
	}
	if f.walks(v) {
		return RuleListWalk
	}
	return RuleHeap
}
