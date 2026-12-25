package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// hoistInout makes the calls in the expressions of a statement that write an
// argument (inoutArgs) before the statement: if a.Pop() > 1 is
//
//	let r ← T.Pop a
//	a := r.2
//	if r.1 > 1 then
//
// The call gives its result and the new value of its argument, so it is no Lean
// expression by itself. lhs are the targets of an assignment, and direct is a
// call that the caller translates with its own write-back, or nil.
//
// Go makes the calls of a statement from left to right, and it does not say if a
// variable is read before or after a call. So the calls can be first only if:
//
//   - Go always makes the call: it is not in the right side of && or ||, nor in a
//     function literal;
//   - no other call is before it, also in a target, unless that call is made first
//     too;
//   - nothing else in the statement can read what the call writes: no use of its
//     variable, and no variable that can hold memory. A function that writes its
//     argument only because it locks a mutex of it is an exception (onlyLocks): in
//     a program with no data race, a read of the statement gives the same value
//     before the lock and after it.
//
// A call that is not like this is an error (inoutWhy has the reason). So is one in
// a place where the caller does not use hoistInout, as the condition of a loop.
func (f *funcCtx) hoistInout(ind int, direct *ast.CallExpr, lhs []ast.Expr, exprs ...ast.Expr) {
	t := f.t
	var sites []*ast.CallExpr
	why := map[*ast.CallExpr]string{}
	var other *ast.CallExpr // a call that stays in the statement
	atomic := false
	var walk func(n ast.Node, cond bool)
	walk = func(n ast.Node, cond bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.FuncLit:
				return false
			case *ast.BinaryExpr:
				if m.Op == token.LAND || m.Op == token.LOR {
					walk(m.X, cond)
					walk(m.Y, true)
					return false
				}
			case *ast.CallExpr:
				if t.noCall(m) {
					return true
				}
				walk(m.Fun, cond)
				for _, a := range m.Args {
					walk(a, cond)
				}
				if place, _ := t.atomicHavoc(m); place != nil {
					atomic = true
				}
				if m == direct || !t.plainInout(m) {
					other = m
					return false
				}
				sites = append(sites, m)
				switch {
				case cond:
					why[m] = "the call is in the right side of && or ||, so Go does not always make the call"
				case other != nil:
					why[m] = "the call is after another call in the statement"
				}
				return false
			}
			return true
		})
	}
	// Go makes the calls in the targets of an assignment (a[f(k)] = …) before the
	// calls of the right side.
	for _, l := range lhs {
		ast.Inspect(l, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok && !t.noCall(c) {
				other = c
			}
			return other == nil
		})
	}
	for _, e := range exprs {
		walk(e, false)
	}
	if len(sites) == 0 {
		return
	}
	reads := append([]ast.Expr(nil), exprs...)
	for _, l := range lhs {
		if _, ok := ast.Unparen(l).(*ast.Ident); !ok {
			reads = append(reads, l)
		}
	}
	for _, c := range sites {
		if why[c] != "" {
			continue
		}
		switch {
		case f.lit != nil:
			why[c] = "the call is in a function literal"
		case f.heap:
			why[c] = "the call is in a function that uses the heap or a variable of the package that changes"
		case atomic:
			why[c] = "the call is in a statement with an atomic operation"
		case t.rec[t.calledFunc(c).Origin()] != nil:
			why[c] = "it is a call of a recursive function"
		case !t.onlyLocks(t.calledFunc(c)):
			if name := f.readsBeside(c, reads); name != "" {
				why[c] = "the statement also uses " + name + ", which can have the memory that the call writes: Go does not say which is first"
			}
		}
	}
	if f.inoutWhy == nil {
		f.inoutWhy = map[*ast.CallExpr]string{}
	}
	if f.hoisted == nil {
		f.hoisted = map[*ast.CallExpr]string{}
	}
	for _, c := range sites {
		if why[c] != "" {
			f.inoutWhy[c] = why[c]
			continue
		}
		n := len(t.inoutArgs(c))
		f.callWithWriteBack(c, nil, ind)
		f.hoisted[c] = f.lastCallResult + proj(0, 1+n)
	}
}

// noCall tells if c is a conversion, len or cap: no function runs.
func (t *translator) noCall(c *ast.CallExpr) bool {
	return t.info.Types[c.Fun].IsType() || isBuiltinCall(t.info, c, "len") || isBuiltinCall(t.info, c, "cap")
}

// plainInout tells if c is a call of a function of the program with one result
// that writes an argument.
func (t *translator) plainInout(c *ast.CallExpr) bool {
	fn := t.calledFunc(c)
	if fn == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) || t.stateWrite(c) != nil {
		return false
	}
	return t.resultCount(c) == 1 && len(t.inoutArgs(c)) > 0
}

// readsBeside gives the name of a variable that exprs use outside the call c, and
// that can have memory that c writes: one that can hold memory, or whose address the
// function takes (bump(&x), p := &x). "" is none.
func (f *funcCtx) readsBeside(c *ast.CallExpr, exprs []ast.Expr) string {
	t := f.t
	name := ""
	for _, e := range exprs {
		ast.Inspect(e, func(n ast.Node) bool {
			if n == ast.Node(c) {
				return false
			}
			if id, ok := n.(*ast.Ident); ok && name == "" {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && (mayHold(v.Type()) || f.addressed(v)) {
					name = id.Name
				}
			}
			return true
		})
	}
	return name
}

// addressed tells if the function takes the address of the variable v or of a
// place in it, also for the receiver of a method.
func (f *funcCtx) addressed(v *types.Var) bool {
	t := f.t
	found := false
	is := func(e ast.Expr) {
		if root, _ := t.placeRoot(e); root != nil && t.info.Uses[root] == types.Object(v) {
			found = true
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				is(n.X)
			}
		case *ast.CallExpr:
			if _, args, addrRecv := t.callArgs(n); addrRecv {
				is(args[0])
			}
		case *ast.SliceExpr:
			if _, ok := t.typeOf(n.X).Underlying().(*types.Array); ok {
				is(n.X)
			}
		}
		return !found
	})
	return found
}

// onlyLocks tells if the function fn of the package writes its arguments only
// because it locks a mutex of them (lockHavoc): its body has no function literal,
// no address of a place, no write other than of a local variable, and each call
// that writes an argument is a Lock or an RLock.
func (t *translator) onlyLocks(fn *types.Func) bool {
	var fd *ast.FuncDecl
	for _, d := range t.funcDecls() {
		if t.info.Defs[d.Name] == types.Object(fn.Origin()) {
			fd = d
		}
	}
	if fd == nil {
		return false // of another package
	}
	params := map[types.Object]bool{}
	for _, p := range allParams(fn.Origin().Type().(*types.Signature)) {
		params[p] = true
	}
	local := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && !params[t.info.Uses[id]]
	}
	ok := true
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			ok = false
		case *ast.UnaryExpr:
			ok = ok && n.Op != token.AND
		case *ast.IncDecStmt:
			ok = ok && local(n.X)
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				ok = ok && local(l)
			}
		case *ast.RangeStmt:
			ok = ok && n.Tok != token.ASSIGN
		case *ast.CallExpr:
			if isBuiltinCall(t.info, n, "delete") || isBuiltinCall(t.info, n, "clear") || isBuiltinCall(t.info, n, "append") {
				ok = false
			}
			if place, _ := t.lockHavoc(n); place == nil && len(t.inoutArgs(n)) > 0 {
				ok = false
			}
		}
		return ok
	})
	return ok
}

// onlyCall gives the call that is the only expression of the list, or nil.
func onlyCall(exprs []ast.Expr) *ast.CallExpr {
	if len(exprs) != 1 {
		return nil
	}
	c, _ := ast.Unparen(exprs[0]).(*ast.CallExpr)
	return c
}
