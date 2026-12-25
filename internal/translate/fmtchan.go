package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// The values of a channel (issue #1047).
//
// A value that a receive gives is the zero value or one that a send gave to the
// channel. For a local variable that has only channels of make, the sends are in
// the function that declares the variable, also in its function literals, and in
// the functions of the package that get the channel as an argument, if the code
// gives it to no other code that can send. So sources (fmtsource.go) takes
// the values of these sends.

// received adds the values that a receive from ch gives.
func (w *srcWalk) received(ch ast.Expr) bool {
	t := w.t
	id, ok := ast.Unparen(ch).(*ast.Ident)
	if !ok {
		return false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || v.IsField() || v.Parent() == t.pkg.Scope() {
		return false
	}
	if w.seenVar[v] {
		return true
	}
	w.seenVar[v] = true
	sends, ok := t.channelSends(v)
	if !ok {
		return false
	}
	// The code that sends a value, and each receive, can have it.
	shared := w.shared
	defer func() { w.shared = shared }()
	w.shared = true
	for _, e := range sends {
		if !w.expr(e) {
			return false
		}
	}
	return true
}

// channelSends gives the values that the code sends to the channels of v, a
// local variable, or ok = false if other code can send, or if v can have a
// channel that is not one of make.
func (t *translator) channelSends(v *types.Var) (sends []ast.Expr, ok bool) {
	u := t.localUses()[v]
	if u == nil || !u.declared || u.other || t.isNamedResult(v) {
		return nil, false
	}
	for _, s := range u.values {
		c, isCall := ast.Unparen(s.e).(*ast.CallExpr)
		if !isCall {
			return nil, false
		}
		if b, isBuiltin := t.builtinName(c); !isBuiltin || b != "make" {
			return nil, false
		}
	}
	w := &chanWalk{t: t, seen: map[*types.Var]bool{}}
	ok = w.uses(v)
	return w.sends, ok
}

// isNamedResult tells if v is a named result of a function, which a return with no
// values gives to the caller.
func (t *translator) isNamedResult(v *types.Var) (named bool) {
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if ft, ok := n.(*ast.FuncType); ok && ft.Results != nil && ft.Results.Pos() <= v.Pos() && v.Pos() < ft.Results.End() {
				named = true
			}
			return !named && (n == nil || n.Pos() <= v.Pos() && v.Pos() < n.End())
		})
	}
	return named
}

// chanWalk collects what the code sends to a channel, by the variables that have
// it: a local variable, and the parameters of the functions of the package that
// get it. (The translator makes such a function of a function literal: see
// closurelift.go.)
type chanWalk struct {
	t     *translator
	seen  map[*types.Var]bool
	sends []ast.Expr
}

// uses adds the values of the sends of v, and gives false if a use of v gives the
// channel to code that it does not follow and that can send.
func (w *chanWalk) uses(v *types.Var) bool {
	if w.seen[v] {
		return true
	}
	w.seen[v] = true
	var ids []*ast.Ident
	for _, f := range w.t.files {
		for _, d := range f.Decls {
			if d.Pos() <= v.Pos() && v.Pos() < d.End() {
				ast.Inspect(d, func(n ast.Node) bool {
					if id, ok := n.(*ast.Ident); ok && w.t.info.Uses[id] == v {
						ids = append(ids, id)
					}
					return true
				})
			}
		}
	}
	for _, id := range ids {
		if !w.use(id) {
			return false
		}
	}
	return true
}

// use is uses for one use of a channel. The channel goes to no other code that
// can send in a send, a receive, a range, close, len and cap, a comparison, an
// assignment to the variable (localUses has the value), and an argument for a
// parameter of a type <-chan T.
func (w *chanWalk) use(id *ast.Ident) bool {
	t := w.t
	var e ast.Node = id
	up := t.nodeParent(e)
	for {
		if _, paren := up.(*ast.ParenExpr); !paren {
			break
		}
		e, up = up, t.nodeParent(up)
	}
	switch p := up.(type) {
	case *ast.SendStmt:
		w.sends = append(w.sends, p.Value)
		return e == p.Chan
	case *ast.UnaryExpr:
		return p.Op == token.ARROW
	case *ast.BinaryExpr:
		return p.Op == token.EQL || p.Op == token.NEQ
	case *ast.RangeStmt:
		return e == p.X
	case *ast.AssignStmt:
		return slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool { return l == e })
	case *ast.CallExpr:
		if b, isBuiltin := t.builtinName(p); isBuiltin {
			return b == "close" || b == "len" || b == "cap"
		}
		i := slices.IndexFunc(p.Args, func(a ast.Expr) bool { return a == e })
		sig, isSig := t.info.TypeOf(p.Fun).(*types.Signature)
		if i < 0 || !isSig || i >= sig.Params().Len() {
			return false
		}
		c, isChan := sig.Params().At(i).Type().Underlying().(*types.Chan)
		if !isChan {
			return false
		}
		if c.Dir() == types.RecvOnly {
			return true
		}
		fn := t.callee(p)
		if fn == nil || t.declOf(fn) == nil {
			return false
		}
		// (callee gives nil for a method expression, whose receiver is an argument.)
		return w.uses(fn.Origin().Type().(*types.Signature).Params().At(i))
	}
	return false
}
