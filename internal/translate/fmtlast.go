package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// The value of a variable at one use, and who else has it (issue #1046).
//
// sources (fmtsource.go) takes each assignment to a variable. For a use in the
// function that declares the variable, lastValue finds the one assignment that
// gives the value: it goes back through the statements before the use, and out
// of the blocks around it. It gives up, and sources takes each assignment, if
// another order is possible, or if the variable is a parameter or a named result:
//   - a function literal in the function uses the variable, since a goroutine or
//     a defer can run it between the assignment and the use, or the use is in a
//     function literal and the variable is of the code around it;
//   - the address of the variable is taken;
//   - a statement between the assignment and the use, or a loop around the use,
//     also assigns the variable;
//   - the function has a goto or a fallthrough.
//
// An error of the standard library (cleanStd) that is in the variable is private
// if no other code has it, so that the code that could write it (stdErrorWrites)
// does not have it either:
//   - the assignment gives the result of a call. After err := e, another name
//     has the same error, before and after the assignment;
//   - each use between the assignment and the use only reads it, or returns it;
//   - the use is not in the call of a defer or a go statement, which runs after,
//     or together with, the code that follows.
//
// sources then needs only that the program writes no error variable of the
// standard library, which such an error can wrap.

// lastValue gives the value that id, a use of a local variable v, has: v gets it
// from def, and zero tells that it is the zero value (var err error). private
// tells if no other code can have the value. ok is false if go2lean does not
// know which assignment gives the value.
func (t *translator) lastValue(id *ast.Ident, v *types.Var) (def localValue, zero, private, ok bool) {
	body := t.varBody(id, v)
	if body == nil {
		return def, false, false, false
	}
	// passed has the nodes that run between the assignment and the use.
	var passed []ast.Node
	done := func(def localValue, zero bool) (localValue, bool, bool, bool) {
		if !zero && !def.walk && !t.isCall(def.e) || t.usedLater(id) {
			return def, zero, false, true
		}
		for _, n := range passed {
			if !t.onlyShows(n, id, v) {
				return def, zero, false, true
			}
		}
		return def, zero, true, true
	}
	var at ast.Node = id
	for {
		up := t.nodeParent(at)
		if up == nil {
			return def, false, false, false
		}
		var before []ast.Stmt
		switch p := up.(type) {
		case *ast.BlockStmt:
			switch t.nodeParent(p).(type) {
			case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				// Only one of the clauses runs (no fallthrough: varBody).
			default:
				before = stmtsBefore(p.List, at)
			}
		case *ast.CaseClause:
			before = stmtsBefore(p.Body, at)
		case *ast.CommClause:
			if p.Comm != nil && at != p.Comm {
				before = append([]ast.Stmt{p.Comm}, stmtsBefore(p.Body, at)...)
			}
		case *ast.IfStmt:
			if at != p.Init {
				before = []ast.Stmt{p.Init}
				passed = append(passed, p.Cond)
			}
		case *ast.SwitchStmt:
			if at != p.Init {
				before = []ast.Stmt{p.Init}
				if p.Tag != nil {
					passed = append(passed, p.Tag)
				}
				for _, c := range p.Body.List {
					for _, e := range c.(*ast.CaseClause).List {
						passed = append(passed, e)
					}
				}
			}
		case *ast.TypeSwitchStmt:
			if at != p.Init {
				before = []ast.Stmt{p.Init}
				passed = append(passed, p.Assign)
			}
		case *ast.ForStmt, *ast.RangeStmt:
			// An iteration can come after another one.
			if t.assignsVar(p, v) {
				return def, false, false, false
			}
			passed = append(passed, p)
			if f, isFor := p.(*ast.ForStmt); isFor && at != f.Init {
				before = []ast.Stmt{f.Init}
			}
		case ast.Stmt:
			// The rest of the statement can run before the use.
			passed = append(passed, p)
		}
		for i := len(before) - 1; i >= 0; i-- {
			s := before[i]
			if s == nil {
				continue
			}
			if d, isZero, found := t.givesValue(s, v); found {
				return done(d, isZero)
			}
			if t.assignsVar(s, v) {
				return def, false, false, false
			}
			passed = append(passed, s)
		}
		if up == body {
			if v.Pos() < body.Pos() {
				return done(localValue{walk: true, i: -1}, false) // by varBody
			}
			return def, false, false, false
		}
		at = up
	}
}

// isCall tells if e is a call, not a conversion.
func (t *translator) isCall(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && !t.info.Types[c.Fun].IsType()
}

// usedLater tells if id is in the call of a defer or a go statement, so that the
// code after the statement can run before the use of the value.
func (t *translator) usedLater(id *ast.Ident) bool {
	for n := t.nodeParent(id); n != nil; n = t.nodeParent(n) {
		switch n.(type) {
		case *ast.DeferStmt, *ast.GoStmt:
			return true
		case *ast.FuncLit:
			return false // the code of the literal, not an argument of the call
		}
	}
	return false
}

// varBody gives the body of the function that has id, a use of v, or nil if the
// code of lastValue cannot follow the order of the assignments to v there: the
// function does not declare v, or a function literal in it uses v, or it takes
// the address of v, or it has a goto or a fallthrough.
func (t *translator) varBody(id *ast.Ident, v *types.Var) *ast.BlockStmt {
	var body *ast.BlockStmt
	walkErr := false
	for n := t.nodeParent(id); n != nil && body == nil; n = t.nodeParent(n) {
		switch n := n.(type) {
		case *ast.FuncLit:
			body = n.Body
			walkErr = t.isWalkErr(n, v)
		case *ast.FuncDecl:
			body = n.Body
		}
	}
	if body == nil || !walkErr && (v.Pos() < body.Pos() || v.Pos() > body.End()) {
		return nil // also a parameter or a named result
	}
	ok := true
	lits := 0
	var visit func(n ast.Node) bool
	visit = func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
			ast.Inspect(n.Body, visit)
			lits--
			return false
		case *ast.BranchStmt:
			if lits == 0 && (n.Tok == token.GOTO || n.Tok == token.FALLTHROUGH) {
				ok = false
			}
		case *ast.UnaryExpr:
			if x, isIdent := ast.Unparen(n.X).(*ast.Ident); isIdent && n.Op == token.AND && t.info.ObjectOf(x) == v {
				ok = false
			}
		case *ast.Ident:
			if lits > 0 && t.info.ObjectOf(n) == v {
				ok = false
			}
		}
		return ok
	}
	ast.Inspect(body, visit)
	if !ok {
		return nil
	}
	return body
}

// isWalkErr tells if v is the parameter err of lit, the function literal of a
// call of filepath.Walk or filepath.WalkDir: a new error of package os or nil,
// which Walk does not keep.
func (t *translator) isWalkErr(lit *ast.FuncLit, v *types.Var) bool {
	c, ok := t.nodeParent(lit).(*ast.CallExpr)
	sig, isSig := t.info.TypeOf(lit).(*types.Signature)
	return ok && isSig && t.walkLit(c) == lit && sig.Params().At(sig.Params().Len()-1) == v
}

// walkLit gives the function literal of c, a call of filepath.Walk or
// filepath.WalkDir, or nil. The call gives an error of the literal or nil.
func (t *translator) walkLit(c *ast.CallExpr) *ast.FuncLit {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "path/filepath" || fn.Name() != "Walk" && fn.Name() != "WalkDir" || len(c.Args) != 2 {
		return nil
	}
	lit, _ := c.Args[1].(*ast.FuncLit)
	return lit
}

// nodeParent gives the node around n in a declaration of the package. It keeps
// the nodes of one declaration, the last one.
func (t *translator) nodeParent(n ast.Node) ast.Node {
	if t.nodeDecl == nil || n.Pos() < t.nodeDecl.Pos() || n.Pos() >= t.nodeDecl.End() {
		t.nodeDecl, t.nodeParents = nil, map[ast.Node]ast.Node{}
		for _, f := range t.files {
			for _, d := range f.Decls {
				if d.Pos() <= n.Pos() && n.Pos() < d.End() {
					t.nodeDecl = d
				}
			}
		}
		if t.nodeDecl == nil {
			return nil
		}
		var stack []ast.Node
		ast.Inspect(t.nodeDecl, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if len(stack) > 0 {
				t.nodeParents[n] = stack[len(stack)-1]
			}
			stack = append(stack, n)
			return true
		})
	}
	return t.nodeParents[n]
}

// stmtsBefore gives the statements of list before the statement at.
func stmtsBefore(list []ast.Stmt, at ast.Node) []ast.Stmt {
	for i, s := range list {
		if s == at {
			return list[:i]
		}
	}
	return nil
}

// givesValue tells if s is an assignment to v, or its declaration, and gives the
// value.
func (t *translator) givesValue(s ast.Stmt, v *types.Var) (def localValue, zero, found bool) {
	names := func(lhs, rhs []ast.Expr) {
		for i, l := range lhs {
			if id, ok := ast.Unparen(l).(*ast.Ident); ok && t.info.ObjectOf(id) == v {
				found = true
				switch {
				case len(rhs) == 0:
					zero = true
				case len(rhs) == len(lhs):
					def = localValue{e: rhs[i], i: -1}
				default:
					def = localValue{e: rhs[0], i: i}
				}
			}
		}
	}
	switch s := s.(type) {
	case *ast.LabeledStmt:
		return t.givesValue(s.Stmt, v)
	case *ast.AssignStmt:
		names(s.Lhs, s.Rhs)
	case *ast.DeclStmt:
		for _, spec := range s.Decl.(*ast.GenDecl).Specs {
			if vs, ok := spec.(*ast.ValueSpec); ok {
				lhs := make([]ast.Expr, len(vs.Names))
				for i, id := range vs.Names {
					lhs[i] = id
				}
				names(lhs, vs.Values)
			}
		}
	}
	return def, zero, found
}

// onlyShows tells if each use of v in n, other than use, gives its value to no
// other code: a comparison, a result of the function, the first argument of
// errors.Is (which gives the target to a method of the error, not the error to
// one of the target), a call of its method Error, and an argument of a print. fmt.Errorf can wrap the value,
// so it must be a result.
func (t *translator) onlyShows(n ast.Node, use *ast.Ident, v *types.Var) bool {
	ok := true
	ast.Inspect(n, func(x ast.Node) bool {
		if id, isIdent := x.(*ast.Ident); isIdent && id != use && t.info.ObjectOf(id) == v {
			ok = ok && t.readUse(id, use)
		}
		return ok
	})
	return ok
}

// readUse is onlyShows for the use id. A return that also has use gives the value
// two times: return err, err.
func (t *translator) readUse(id, use *ast.Ident) bool {
	inReturn := func(r ast.Node) bool {
		_, isReturn := r.(*ast.ReturnStmt)
		return isReturn && (use.Pos() < r.Pos() || use.Pos() >= r.End())
	}
	var e ast.Node = id
	up := t.nodeParent(e)
	for {
		if _, paren := up.(*ast.ParenExpr); !paren {
			break
		}
		e, up = up, t.nodeParent(up)
	}
	switch p := up.(type) {
	case *ast.BinaryExpr:
		return p.Op == token.EQL || p.Op == token.NEQ
	case *ast.ReturnStmt:
		return inReturn(p)
	case *ast.AssignStmt:
		return slices.Contains(p.Lhs, ast.Expr(id)) // err = fmt.Errorf("a: %w", err)
	case *ast.SelectorExpr:
		// The Error method of an error of the standard library only reads it.
		c, isCall := t.nodeParent(p).(*ast.CallExpr)
		return isCall && c.Fun == p && p.Sel.Name == "Error"
	case *ast.CallExpr:
		fn := t.callee(p)
		if fn == nil || fn.Pkg() == nil || e == p.Fun {
			return false
		}
		switch path := fn.Pkg().Path(); {
		case path == "errors" && fn.Name() == "Is":
			return e == p.Args[0]
		case path == "fmt" && fn.Name() == "Errorf":
			return inReturn(t.nodeParent(p))
		case path == "fmt" || path == "log":
			return fmtPrintFamily[fn.Name()]
		}
	}
	return false
}
