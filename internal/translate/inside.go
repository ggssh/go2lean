package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The code inside a construct that the translator rejects.
//
// A goroutine or a select is one error for the translation, because nothing
// of it has a model. But go2lean needs lists what is left to do, so with
// opts.survey the translator also looks at the statements and the expressions
// inside (issue #928): the text that it makes for them goes nowhere, and only
// their errors count.

// inside runs step for its errors, if this is a survey. step sees code that no
// translation expects there, so a panic in it is not a bug to report.
func (f *funcCtx) inside(step func()) {
	if !f.t.opts.survey {
		return
	}
	loops, switches := f.loops, f.switches
	defer func() {
		f.loops, f.switches = loops, switches
		_ = recover()
	}()
	step()
}

// insideCall looks at the call of a go statement.
func (f *funcCtx) insideCall(c *ast.CallExpr, ind int) {
	lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit)
	if !ok {
		f.inside(func() { f.stmt(&ast.ExprStmt{X: c}, ind) })
		return
	}
	for _, a := range c.Args {
		f.inside(func() { f.value(a) })
	}
	f.inside(func() { f.funcLit(lit, nil) })
}

// insideSelect looks at the channels, the values and the bodies of a select.
func (f *funcCtx) insideSelect(s *ast.SelectStmt, ind int) {
	if !f.t.opts.survey {
		return
	}
	saved := f.selectAt
	f.selectAt = &[2]int{f.loops, f.switches}
	defer func() { f.selectAt = saved }()
	for _, c := range s.Body.List {
		cc := c.(*ast.CommClause)
		var recv ast.Expr
		switch comm := cc.Comm.(type) {
		case *ast.SendStmt:
			f.inside(func() { f.value(comm.Chan) })
			f.inside(func() { f.value(comm.Value) })
		case *ast.ExprStmt:
			recv = comm.X
		case *ast.AssignStmt:
			recv = comm.Rhs[0]
		}
		if u, ok := ast.Unparen(recv).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			f.inside(func() { f.value(u.X) })
		}
		for _, st := range cc.Body {
			f.inside(func() { f.stmt(st, ind+1) })
		}
	}
}

// breaksSelect says that a break here ends a select that insideSelect looks
// at: the select has the error.
func (f *funcCtx) breaksSelect() bool {
	return f.selectAt != nil && *f.selectAt == [2]int{f.loops, f.switches}
}

// insideRange looks at the value and the body of a range that has no model.
func (f *funcCtx) insideRange(s *ast.RangeStmt, ind int) {
	f.inside(func() { f.value(s.X) })
	f.loops++
	saved := f.switches
	f.switches = 0
	for _, st := range s.Body.List {
		f.inside(func() { f.stmt(st, ind+1) })
	}
	f.switches = saved
	f.loops--
}

// libraryCall gives the error for a call of a function or a method of another
// package that a concurrent program has no model for, with its name, and looks
// at the arguments. It returns false for any other call.
func (sf *sysFunc) libraryCall(c *ast.CallExpr) bool {
	fn := sf.t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg() == sf.t.pkg {
		return false
	}
	sf.errorf(c, "a call of "+fn.FullName())
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && fn.Type().(*types.Signature).Recv() != nil {
		sf.insideExpr(sel.X)
	}
	for _, a := range c.Args {
		sf.insideExpr(a)
	}
	return true
}

// insideExpr looks at the library calls and the function literals in an
// expression that has no model, and not at the expression itself.
func (sf *sysFunc) insideExpr(e ast.Expr) {
	sf.inside(func() {
		ast.Inspect(e, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				sf.insideLit(n)
				return false
			case *ast.CallExpr:
				if sf.callee(n) != nil || sf.cloneCall(n) {
					return true
				}
				if _, ok := sf.atomicCall(n); ok {
					return true
				}
				return !sf.libraryCall(n) // it looks at the arguments
			}
			return true
		})
	})
}

// inside is funcCtx.inside for a concurrent program.
func (sf *sysFunc) inside(step func()) {
	if !sf.t.opts.survey {
		return
	}
	lit, loops, depth, defers := sf.lit, sf.loops, sf.depth, sf.defers
	defer func() {
		sf.lit, sf.loops, sf.depth, sf.defers = lit, loops, depth, defers
		_ = recover()
	}()
	step()
}

func (sf *sysFunc) insideBlock(list []ast.Stmt) {
	for _, s := range list {
		sf.inside(func() { sf.stmt(s, sf.index) })
	}
}

// insideLit looks at the body of a function literal that has no model.
func (sf *sysFunc) insideLit(lit *ast.FuncLit) {
	sf.inside(func() {
		// A return in it is a return of the literal, and its loops and
		// deferred calls are its own.
		sf.lit, sf.loops, sf.defers = lit, nil, nil
		sf.insideBlock(lit.Body.List)
	})
}

func (sf *sysFunc) insideDefer(c *ast.CallExpr) {
	if lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit); ok {
		sf.insideLit(lit)
		return
	}
	sf.inside(func() { sf.callStmt(c, c) })
}

// insideStmt looks at the statements of a switch or of a label.
func (sf *sysFunc) insideStmt(s ast.Stmt) {
	sf.inside(func() {
		switch s := s.(type) {
		case *ast.LabeledStmt:
			sf.stmt(s.Stmt, sf.index)
		case *ast.SwitchStmt:
			if s.Init != nil {
				sf.stmt(s.Init, sf.index)
			}
			if s.Tag != nil {
				sf.inside(func() { sf.expr(s.Tag) })
			}
			for _, c := range s.Body.List {
				for _, e := range c.(*ast.CaseClause).List {
					sf.inside(func() { sf.expr(e) })
				}
			}
			sf.insideCases(s.Body)
		case *ast.TypeSwitchStmt:
			if s.Init != nil {
				sf.stmt(s.Init, sf.index)
			}
			// x := v.(type) and v.(type): the value v.
			ast.Inspect(s.Assign, func(n ast.Node) bool {
				if a, ok := n.(*ast.TypeAssertExpr); ok {
					sf.insideExpr(a.X)
					return false
				}
				return true
			})
			sf.insideCases(s.Body)
		}
	})
}

// insideRange looks at the value and the body of a range that has no model.
func (sf *sysFunc) insideRange(s *ast.RangeStmt) {
	sf.insideExpr(s.X)
	sf.inside(func() {
		// A break and a continue in the body are of this loop, and a defer
		// in it is in a loop.
		loop := loopLabels{brk: sf.newLabel(), cont: sf.newLabel()}
		sf.loops = append(sf.loops[:len(sf.loops):len(sf.loops)], loop)
		sf.insideBlock(s.Body.List)
	})
}

func (sf *sysFunc) insideCases(body *ast.BlockStmt) {
	// A break in a case ends the switch.
	end := sf.newLabel()
	sf.loops = append(sf.loops[:len(sf.loops):len(sf.loops)], loopLabels{brk: end})
	for _, c := range body.List {
		sf.insideBlock(c.(*ast.CaseClause).Body)
	}
}
