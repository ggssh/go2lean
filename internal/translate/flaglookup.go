package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Lookup returns a pointer into the flag set, not an owned *flag.Flag.
// Only allow immediate observations or a local used for such observations.
func (f *funcCtx) flagLookupAllowed(c *ast.CallExpr) bool {
	if f.fd == nil || f.pure {
		return false
	}
	if f.flagLookupRead(c) {
		return true
	}
	s, ok := f.parentOf(c).(*ast.AssignStmt)
	if !ok || s.Tok != token.DEFINE || len(s.Lhs) != 1 || ast.Unparen(s.Rhs[0]) != c {
		return false
	}
	id, ok := s.Lhs[0].(*ast.Ident)
	if !ok {
		return false
	}
	for _, use := range f.facts().uses[f.t.info.Defs[id]] {
		if !f.flagLookupRead(use) {
			return false
		}
	}
	return true
}

func (f *funcCtx) flagLookupRead(e ast.Expr) bool {
	switch p := f.parentOf(e).(type) {
	case *ast.BinaryExpr:
		return (p.Op == token.EQL || p.Op == token.NEQ) &&
			(isNil(f.t.info, p.X) || isNil(f.t.info, p.Y))
	case *ast.SelectorExpr:
		if ast.Unparen(p.X) != e {
			return false
		}
		switch p.Sel.Name {
		case "Name", "Usage", "DefValue":
		default:
			return false
		}
		switch owner := f.parentOf(p).(type) {
		case *ast.UnaryExpr:
			return owner.Op != token.AND
		case *ast.AssignStmt:
			for _, lhs := range owner.Lhs {
				if ast.Unparen(lhs) == p {
					return false
				}
			}
		case *ast.RangeStmt:
			return ast.Unparen(owner.X) == p
		}
		return true
	}
	return false
}

func (f *funcCtx) flagLookupLocal(obj types.Object, at ast.Node) bool {
	path, name, ptr := sysNamed(obj.Type())
	if path != "flag" || name != "Flag" || !ptr || f.fd == nil {
		return false
	}
	s, ok := f.parentOf(at).(*ast.AssignStmt)
	if !ok || s.Tok != token.DEFINE || len(s.Rhs) != 1 || len(s.Lhs) != 1 {
		return false
	}
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	return ok && f.t.flagSetMethod(c, "Lookup")
}
