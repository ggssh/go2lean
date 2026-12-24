package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// What a //lean:trusted body does after it returns (issue #906). The model of a
// call has no effect after the return, so a goroutine that can still run then
// must write nothing that the translated code sees: not the memory of a
// parameter (usedLater), not the state (checkTrustedLate) and not the memory
// of a result (lateLocals). A goroutine is no problem if go2lean sees that the
// body waits for it (joined).

// findLate finds the code of the body that can run after the function
// returns: a go statement that the body does not wait for, and a function or a
// value that the body gives to the library, which can call it later (runsLater).
func (b *bodyFlow) findLate() {
	if b.fd.Body == nil {
		return
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.GoStmt:
			if b.joined(n, n.Call) {
				b.waited = append(b.waited, n)
			} else {
				b.late = append(b.late, lateCode{n.Pos(), n.End(), false})
			}
		case *ast.AssignStmt:
			if slices.ContainsFunc(n.Lhs, b.outsidePlace) {
				b.late = append(b.late, lateCode{n.Pos(), n.End(), true}) // http.DefaultTransport = x
			}
		case *ast.CallExpr:
			if fn := b.t.callee(n); b.t.runsLater(fn) {
				if b.joined(n, n) {
					b.waited = append(b.waited, n)
				} else {
					b.late = append(b.late, lateCode{n.Pos(), n.End(), false})
				}
			}
		}
		return true
	})
}

// waitedWrites tells if a goroutine that the body waits for can write memory
// or state that is not its own. After a panic the body does not wait.
func (b *bodyFlow) waitedWrites() (writes bool) {
	for _, g := range b.waited {
		ast.Inspect(g, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				if fn := b.t.callee(n); fn == nil && !b.t.info.Types[n.Fun].IsBuiltin() && !b.t.info.Types[n.Fun].IsType() || fn != nil && (fn.Pkg() == b.t.pkg || b.t.isDep(fn.Pkg())) {
					_, isLit := ast.Unparen(n.Fun).(*ast.FuncLit)
					writes = writes || !isLit
				}
			case *ast.Ident:
				v, ok := b.t.info.Uses[n].(*types.Var)
				if !ok || v.IsField() || g.Pos() <= v.Pos() && v.Pos() < g.End() {
					return true
				}
				writes = writes || b.isTarget(n) || holdsVisible(v.Type()) && !isWaitGroup(v.Type()) && !isChan(v.Type()) && b.memory(n, flowState{})&usedWrite != 0
			}
			return true
		})
	}
	return writes
}

func isChan(ty types.Type) bool {
	_, ok := ty.Underlying().(*types.Chan)
	return ok
}

// recovers tells if the code after a panic in the body can run: the body calls
// recover, not in a goroutine of its own, or its contract permits a panic.
func (b *bodyFlow) recovers() bool {
	found := docHas(b.fd.Doc, "//lean:may_panic")
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.GoStmt); ok {
			return false
		}
		if c, ok := n.(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "recover") {
			found = true
		}
		return true
	})
	return found
}

// outsidePlace tells if the assignment target e can be a place of the standard
// library or of another module that can hold a function or an interface: its
// package can call the value later. It is a part of a package-level variable
// (http.DefaultClient.Transport), or it is behind a pointer that can have the
// address of one (c := http.DefaultClient; c.Transport = x).
func (b *bodyFlow) outsidePlace(e ast.Expr) bool {
	t := b.t
	outside := func(p *types.Package) bool { return p != nil && p != t.pkg && !t.isDep(p) }
	ty := t.typeOf(e)
	if ty == nil || !holdsCode(ty) && !t.holdsInterface(ty) {
		return false
	}
	owner, pointer := false, false
	for x := ast.Unparen(e); ; {
		if n, ok := types.Unalias(t.typeOf(x)).(*types.Named); ok && outside(n.Obj().Pkg()) {
			owner = true
		}
		if _, ok := t.typeOf(x).Underlying().(*types.Signature); ok {
			owner = true
		}
		switch y := x.(type) {
		case *ast.SelectorExpr:
			if v, ok := t.info.Uses[y.Sel].(*types.Var); ok && isGlobalVar(v) {
				return outside(v.Pkg())
			}
			if s := t.info.Selections[y]; s != nil && s.Indirect() {
				pointer = true
			}
			x = ast.Unparen(y.X)
		case *ast.StarExpr:
			pointer, x = true, ast.Unparen(y.X)
		case *ast.IndexExpr:
			pointer, x = true, ast.Unparen(y.X)
		case *ast.Ident:
			v, ok := t.info.ObjectOf(y).(*types.Var)
			if !ok {
				return false
			}
			if isGlobalVar(v) && outside(v.Pkg()) {
				return true // with a dot import
			}
			return pointer && owner && !b.isFresh(v)
		default:
			return pointer && owner // f().x = y
		}
	}
}

// joined tells if the function waits for the goroutine that n, a statement or
// the call of a Go method, starts: with a sync.WaitGroup or an
// errgroup.Group, or with a channel that the goroutine closes. It knows only
// the usual forms:
//
//	var w sync.WaitGroup; w.Add(1); go func() { defer w.Done(); … }(); w.Wait()
//	w.Go(func() { … }); w.Wait()
//	c := make(chan struct{}); go func() { defer close(c); … }(); <-c
//
// The variable is a local one with no other use, and the wait is a statement
// of the function body, after n and with no return between them.
func (b *bodyFlow) joined(n ast.Node, c *ast.CallExpr) bool {
	t := b.t
	if _, isGo := n.(*ast.GoStmt); !isGo {
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "Go" {
			return false
		}
		v := b.localVar(sel.X)
		return v != nil && b.ownGroup(v) && b.groupUses(v, false) && b.waits(n, v)
	}
	lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit)
	if !ok || len(lit.Body.List) == 0 {
		return false
	}
	d, ok := lit.Body.List[0].(*ast.DeferStmt)
	if !ok {
		return false
	}
	if isBuiltinCall(t.info, d.Call, "close") {
		v := b.localVar(d.Call.Args[0])
		if v == nil || len(b.uses[v]) != 2 || b.inLoop(n) || !b.madeChan(v) {
			return false
		}
		return b.waits(n, v)
	}
	sel, ok := d.Call.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Done" || !isWaitGroup(t.typeOf(sel.X)) {
		return false
	}
	v := b.localVar(sel.X)
	return v != nil && b.ownGroup(v) && b.groupUses(v, true) && b.waits(n, v)
}

// ownGroup tells if no other code has the group v, if it is a sync.WaitGroup:
// v is not a pointer, or its declaration makes the group. Else the other code
// can call Done, and Wait returns too early.
func (b *bodyFlow) ownGroup(v *types.Var) (own bool) {
	if _, ok := v.Type().Underlying().(*types.Pointer); !ok || !isWaitGroup(v.Type()) {
		return true
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == len(as.Rhs) {
			for i, l := range as.Lhs {
				own = own || b.isVar(l, v) && b.newValue(as.Rhs[i], v)
			}
		}
		return true
	})
	return own
}

func isWaitGroup(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "sync" && name == "WaitGroup"
}

// localVar gives the local variable that e is, or nil.
func (b *bodyFlow) localVar(e ast.Expr) *types.Var {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	v, _ := b.t.info.Uses[id].(*types.Var)
	if v == nil || v.Pos() < b.fd.Body.Pos() || v.Pos() >= b.fd.Body.End() {
		return nil
	}
	return v
}

// madeChan tells if v is a channel that its declaration makes.
func (b *bodyFlow) madeChan(v *types.Var) (made bool) {
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && as.Tok == token.DEFINE && b.isVar(as.Lhs[0], v) {
			c, ok := as.Rhs[0].(*ast.CallExpr)
			made = ok && isBuiltinCall(b.t.info, c, "make")
		}
		return true
	})
	return made
}

// groupUses tells if each use of the group v is a call of Go or Wait, or with
// adds a call of Wait, of Done as the first deferred call of a goroutine, or
// of Add that countsGo knows, and if v is declared in the function body.
func (b *bodyFlow) groupUses(v *types.Var, adds bool) bool {
	adding, starts := 0, 0
	for _, id := range b.uses[v] {
		sel, ok := b.parent[id].(*ast.SelectorExpr)
		if !ok {
			return false
		}
		c, ok := b.parent[sel].(*ast.CallExpr)
		if !ok || c.Fun != sel {
			return false
		}
		switch sel.Sel.Name {
		case "Wait":
			if b.inLit(c) {
				return false
			}
		case "Go":
			if adds {
				return false
			}
		case "Done":
			d, ok := b.parent[c].(*ast.DeferStmt)
			if !ok || !adds {
				return false
			}
			body, _ := b.parent[d].(*ast.BlockStmt)
			lit, ok := b.parent[body].(*ast.FuncLit)
			if !ok || body.List[0] != d {
				return false
			}
			g, ok := b.parent[lit].(*ast.CallExpr)
			if _, isGo := b.parent[g].(*ast.GoStmt); !ok || !isGo || g.Fun != lit {
				return false
			}
			starts++
		case "Add":
			if !adds || !b.countsGo(c, v) {
				return false
			}
			adding++
		default:
			return false
		}
	}
	return !adds || adding == starts
}

// countsGo tells if the call c of v.Add adds 1 just before one go statement
// that calls v.Done, or adds the number of the passes of the loop just after
// it, where each pass starts one such goroutine.
func (b *bodyFlow) countsGo(c *ast.CallExpr, v *types.Var) bool {
	es, ok := b.parent[c].(*ast.ExprStmt)
	if !ok || b.inLit(es) {
		return false
	}
	next := b.next(es)
	if tv := b.t.info.Types[c.Args[0]]; tv.Value != nil {
		return tv.Value.ExactString() == "1" && b.startsDone(next, v)
	}
	r, ok := next.(*ast.RangeStmt)
	if !ok || hasCallOtherThanLen(b.t.info, c.Args[0]) {
		return false
	}
	n := types.ExprString(ast.Unparen(c.Args[0]))
	switch b.t.typeOf(r.X).Underlying().(type) {
	case *types.Slice: // not a map, which the loop can make longer
		n = types.ExprString(c.Args[0])
		if n != "len("+types.ExprString(r.X)+")" {
			return false
		}
	case *types.Basic:
		if isString(b.t.typeOf(r.X)) || n != types.ExprString(r.X) {
			return false
		}
	default:
		return false
	}
	// Each pass starts one goroutine, and no pass is left out.
	starts, all := 0, true
	for _, s := range r.Body.List {
		if b.startsDone(s, v) {
			starts++
			continue
		}
		ast.Inspect(s, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.BranchStmt, *ast.ReturnStmt:
				all = false
			}
			return true
		})
	}
	return all && starts == 1
}

func hasCallOtherThanLen(info *types.Info, e ast.Expr) bool {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(info, c, "len") {
		e = c.Args[0]
	}
	return hasCall(info, e)
}

// startsDone tells if s is go func() { defer v.Done(); … }().
func (b *bodyFlow) startsDone(s ast.Stmt, v *types.Var) bool {
	g, ok := s.(*ast.GoStmt)
	if !ok {
		return false
	}
	lit, ok := g.Call.Fun.(*ast.FuncLit)
	if !ok || len(lit.Body.List) == 0 {
		return false
	}
	d, ok := lit.Body.List[0].(*ast.DeferStmt)
	if !ok {
		return false
	}
	sel, ok := d.Call.Fun.(*ast.SelectorExpr)
	return ok && sel.Sel.Name == "Done" && b.isVar(sel.X, v)
}

// next gives the statement after s in its block, or nil.
func (b *bodyFlow) next(s ast.Stmt) ast.Stmt {
	block, ok := b.parent[s].(*ast.BlockStmt)
	if !ok {
		return nil
	}
	if i := slices.Index(block.List, s); i+1 < len(block.List) {
		return block.List[i+1]
	}
	return nil
}

func (b *bodyFlow) inLoop(n ast.Node) bool {
	for ; n != nil; n = b.parent[n] {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			return true
		}
	}
	return false
}

// waits tells if a statement of the function body after the one with n is
// v.Wait() or <-v, and nothing between them returns or jumps.
func (b *bodyFlow) waits(n ast.Node, v *types.Var) bool {
	if b.inLit(n) {
		return false
	}
	top := n
	for b.parent[top] != ast.Node(b.fd.Body) {
		if top = b.parent[top]; top == nil {
			return false
		}
	}
	after := false
	for _, s := range b.fd.Body.List {
		if ast.Node(s) == top {
			after = true
		} else if after && b.isWait(s, v) {
			return true
		}
		if after {
			jumps := false
			ast.Inspect(s, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.ReturnStmt:
					jumps = true
				case *ast.BranchStmt:
					jumps = jumps || n.Tok == token.GOTO
				}
				return true
			})
			if jumps {
				return false
			}
		}
	}
	return false
}

// isWait tells if the first thing that the statement s does is to wait for v:
// v.Wait(), <-v, err := v.Wait(), if err := v.Wait(); … or return v.Wait().
func (b *bodyFlow) isWait(s ast.Stmt, v *types.Var) bool {
	var e ast.Expr
	switch s := s.(type) {
	case *ast.ExprStmt:
		e = s.X
	case *ast.AssignStmt:
		if len(s.Rhs) != 1 {
			return false
		}
		e = s.Rhs[0]
	case *ast.ReturnStmt:
		return slices.ContainsFunc(s.Results, func(r ast.Expr) bool { return b.isWait(&ast.ExprStmt{X: r}, v) })
	case *ast.IfStmt:
		return s.Init != nil && b.isWait(s.Init, v)
	default:
		return false
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return e.Op == token.ARROW && b.isVar(e.X, v)
	case *ast.CallExpr:
		sel, ok := e.Fun.(*ast.SelectorExpr)
		return ok && sel.Sel.Name == "Wait" && b.isVar(sel.X, v)
	}
	return false
}

// lateLocals tells if the late code of the body can write memory of a local
// variable that the caller can have too: in a result, or in a place that
// keeps it.
func (b *bodyFlow) lateLocals() bool {
	if len(b.late) == 0 {
		return false
	}
	params := allParams(b.t.funcObj(b.fd).Type().(*types.Signature))
	for v, ids := range b.uses {
		if isGlobalVar(v) || v.IsField() || slices.Contains(params, v) || v.Pos() < b.fd.Pos() || v.Pos() >= b.fd.End() {
			continue // param and stateUse have these
		}
		writes, given := false, b.results[v] && holdsVisible(v.Type())
		stored := false // the writes of a value that the body gives to the library
		for _, id := range ids {
			var use memUse
			if b.inStore(id) {
				stored = stored || b.memory(id, flowState{})&usedLater != 0
				continue
			}
			late := b.whenRuns(id) == runsLate
			if late && b.isTarget(id) {
				writes = true // the variable itself, whose address another name can have
			}
			if up, ok := b.parent[id].(*ast.SendStmt); ok && up.Chan == id {
				continue
			}
			if c, ok := b.parent[id].(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "close") {
				continue
			}
			use = b.memory(id, flowState{})
			writes = writes || use&usedLater != 0
			given = given || use&(usedResult|usedHidden|usedKeep|opaqueResult) != 0
		}
		if stored && given || writes && (given || !b.declaredIn(v) && holdsVisible(v.Type()) && !b.isFresh(v)) {
			return true
		}
	}
	return false
}

// inStore tells if n is in an assignment of a value that the library can call
// later (outsidePlace).
func (b *bodyFlow) inStore(n ast.Node) bool {
	return slices.ContainsFunc(b.late, func(l lateCode) bool { return l.store && l.from <= n.Pos() && n.End() <= l.to })
}

// declaredIn tells if v is a variable of the late code itself.
func (b *bodyFlow) declaredIn(v *types.Var) bool {
	return slices.ContainsFunc(b.late, func(l lateCode) bool { return l.from <= v.Pos() && v.Pos() < l.to })
}

// isTarget tells if the code writes the variable id, or a part of it, there.
func (b *bodyFlow) isTarget(id *ast.Ident) bool {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.SelectorExpr:
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				return false
			}
			e = p
		case *ast.AssignStmt:
			return p.Tok != token.DEFINE && slices.Contains(p.Lhs, e)
		case *ast.IncDecStmt:
			return true
		case *ast.RangeStmt:
			return p.X != e && p.Tok == token.ASSIGN
		default:
			return false
		}
	}
}
