package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The order of evaluation in a concurrent program.
//
// Go orders the calls, the receives and the atomic operations of a statement,
// and not the reads of variables between them: in y, z := c.n, f() the read of
// c.n can come before or after the call, and the Go compiler often makes the
// call first. The model has one order. So a statement that reads shared memory
// and also has one of these is an error, except where Go has an order: an
// operand is computed before its own call or receive, and the left side of &&
// and || before the right side.

// sysEffects says what an expression does: a read of shared memory that is not
// atomic, and an operation that Go puts in an order: a call of a function of
// the system, a receive or an atomic operation.
type sysEffects struct{ read, op bool }

// sysOrder checks one statement.
type sysOrder struct {
	sf  *sysFunc
	bad bool
}

// orderCheck checks the expressions of a statement, without the statements in
// it: they get a check of their own.
func (sf *sysFunc) orderCheck(s ast.Stmt) {
	o := &sysOrder{sf: sf}
	switch s := s.(type) {
	case *ast.DeclStmt:
		for _, sp := range s.Decl.(*ast.GenDecl).Specs {
			if vs, ok := sp.(*ast.ValueSpec); ok {
				o.all(vs.Values)
			}
		}
	case *ast.AssignStmt:
		var parts []sysEffects
		for _, l := range s.Lhs {
			if s.Tok == token.DEFINE || s.Tok == token.ASSIGN {
				parts = append(parts, o.place(l))
			} else {
				parts = append(parts, o.expr(l)) // x += e reads x
			}
		}
		for _, r := range s.Rhs {
			parts = append(parts, o.expr(r))
		}
		o.join(parts...)
	case *ast.IncDecStmt:
		o.expr(s.X)
	case *ast.SendStmt:
		o.join(o.expr(s.Chan), o.expr(s.Value))
	case *ast.ExprStmt:
		o.expr(s.X)
	case *ast.GoStmt:
		o.expr(s.Call)
	case *ast.DeferStmt:
		o.expr(s.Call)
	case *ast.ReturnStmt:
		o.all(s.Results)
	case *ast.SelectStmt:
		// The channels and the values of all the cases. selectStmt checks the
		// targets.
		var parts []sysEffects
		for _, c := range s.Body.List {
			var recv ast.Expr
			switch comm := c.(*ast.CommClause).Comm.(type) {
			case *ast.SendStmt:
				parts = append(parts, o.expr(comm.Chan), o.expr(comm.Value))
			case *ast.ExprStmt:
				recv = comm.X
			case *ast.AssignStmt:
				recv = comm.Rhs[0]
			}
			if u, ok := ast.Unparen(recv).(*ast.UnaryExpr); ok {
				parts = append(parts, o.expr(u.X))
			}
		}
		o.join(parts...)
	case *ast.IfStmt:
		o.expr(s.Cond)
	case *ast.ForStmt:
		if s.Cond != nil {
			o.expr(s.Cond)
		}
	case *ast.RangeStmt:
		o.expr(s.X)
	}
	if o.bad {
		sf.errorf(s, "a read of shared memory in a statement that also has a call, a receive or an atomic operation (Go does not say which one is first: give one of them to a variable in a statement of its own)")
	}
}

// join gives the effects of parts that Go computes in no fixed order.
func (o *sysOrder) join(parts ...sysEffects) sysEffects {
	var out sysEffects
	for _, p := range parts {
		if out.read && p.op || out.op && p.read {
			o.bad = true
		}
		out = sysEffects{out.read || p.read, out.op || p.op}
	}
	return out
}

func (o *sysOrder) all(list []ast.Expr) sysEffects {
	var parts []sysEffects
	for _, e := range list {
		parts = append(parts, o.expr(e))
	}
	return o.join(parts...)
}

func (o *sysOrder) expr(e ast.Expr) sysEffects {
	sf := o.sf
	if e == nil {
		return sysEffects{}
	}
	if tv := sf.t.info.Types[e]; tv.Value != nil || tv.IsType() || tv.IsNil() {
		return sysEffects{}
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.t.info.Uses[e]
		_, known := sf.locals[obj]
		return sysEffects{read: known && sf.isCell(obj) && !sysAtomic(obj.Type())}
	case *ast.SelectorExpr:
		if _, ft, kind, ok := sf.field(e); ok {
			return sysEffects{read: kind == "cell" && !sysAtomic(ft)}
		}
		return o.expr(e.X)
	case *ast.StarExpr:
		return o.join(o.expr(e.X), sysEffects{read: true})
	case *ast.UnaryExpr:
		switch e.Op {
		case token.AND:
			return o.place(e.X)
		case token.ARROW:
			x := o.expr(e.X)
			x.op = true
			return x
		}
		return o.expr(e.X)
	case *ast.BinaryExpr:
		x, y := o.expr(e.X), o.expr(e.Y)
		if e.Op == token.LAND || e.Op == token.LOR {
			return sysEffects{x.read || y.read, x.op || y.op}
		}
		return o.join(x, y)
	case *ast.IndexExpr:
		return o.join(o.expr(e.X), o.expr(e.Index))
	case *ast.SliceExpr:
		return o.join(o.expr(e.X), o.expr(e.Low), o.expr(e.High), o.expr(e.Max))
	case *ast.CompositeLit:
		_, isMap := sf.t.info.TypeOf(e).Underlying().(*types.Map)
		var parts []sysEffects
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if isMap {
					parts = append(parts, o.expr(kv.Key))
				}
				el = kv.Value
			}
			parts = append(parts, o.expr(el))
		}
		return o.join(parts...)
	case *ast.CallExpr:
		var parts []sysEffects
		if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && sf.t.info.Selections[sel] != nil {
			parts = append(parts, o.place(sel.X)) // the receiver
		}
		out := o.join(append(parts, o.all(e.Args))...)
		fn := sf.t.callee(e)
		if sf.callee(e) != nil || fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync/atomic" {
			out.op = true
		}
		return out
	}
	return sysEffects{}
}

// place gives the effects of an expression that an assignment writes, or whose
// address the program takes: the place itself is not read.
func (o *sysOrder) place(e ast.Expr) sysEffects {
	sf := o.sf
	switch e := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		if _, _, _, ok := sf.field(e); ok {
			return sysEffects{}
		}
		return o.place(e.X)
	case *ast.StarExpr:
		return o.expr(e.X)
	case *ast.IndexExpr:
		if _, ok := sf.t.info.TypeOf(e.X).Underlying().(*types.Array); ok {
			return o.join(o.place(e.X), o.expr(e.Index))
		}
		// The slice or the map is a value that Go reads.
		return o.join(o.expr(e.X), o.expr(e.Index))
	case *ast.CompositeLit:
		return o.expr(e)
	}
	return sysEffects{}
}
