package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// A value that the model changes by returning a new one, such as a
// *regexp.Regexp after Longest or a *bufio.Scanner after Scan, is the same as
// the pointer of Go only if the variable that holds it is the one name of
// that pointer: any other name would see a change that the model gives only
// to this variable. soleNameError checks that.

// soleName says what a variable that is the one name of a pointer may do.
type soleName struct {
	what   string                 // for the message: "Longest on a regexp"
	method func(name string) bool // the methods that may be called on it
	init   func(e ast.Expr) bool  // the values that it may be given: a new pointer that nothing else has
}

// soleNameError gives why the receiver e is not the one name of its pointer,
// or "" if it is. e is a local variable of the function with the body (not a
// parameter, a result, a package variable, a field or an element), it is
// given only values that o.init accepts (or nothing: nil), and each use of it
// is a call of a method that o.method accepts, a comparison with nil, or such
// an assignment. A copy, an argument, a return, an address, a method value, a
// function literal that uses it or a defer would make another name.
func (t *translator) soleNameError(body *ast.BlockStmt, e ast.Expr, o soleName) string {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return o.what + " that is not a local variable (another name of the pointer, such as a field or an element, would see the change that the model gives only to this one)"
	}
	obj, ok := t.info.Uses[id].(*types.Var)
	if !ok || obj.IsField() || obj.Parent() == nil || obj.Parent() == t.pkg.Scope() {
		return o.what + " that is a package-level variable (other functions have the same pointer, and the model changes only this value)"
	}
	if body == nil || obj.Pos() < body.Pos() || obj.Pos() >= body.End() {
		return o.what + " that is a parameter or a result (the caller has the same pointer, and the model changes only this value)"
	}
	reason := ""
	bad := func(why string) {
		if reason == "" {
			reason = o.what + " " + why
		}
	}
	uses := func(x *ast.Ident) bool { return t.info.Uses[x] == obj || t.info.Defs[x] == obj }
	// A function literal that uses the variable has the same pointer.
	ast.Inspect(body, func(n ast.Node) bool {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return true
		}
		ast.Inspect(lit.Body, func(m ast.Node) bool {
			if x, ok := m.(*ast.Ident); ok && uses(x) {
				bad("that a function literal uses (the literal has the same pointer)")
			}
			return true
		})
		return false
	})
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		defer func() { stack = append(stack, n) }()
		x, ok := n.(*ast.Ident)
		if !ok || !uses(x) || len(stack) == 0 {
			return true
		}
		switch p := stack[len(stack)-1].(type) {
		case *ast.SelectorExpr:
			if p.X == ast.Expr(x) && len(stack) >= 2 {
				if c, ok := stack[len(stack)-2].(*ast.CallExpr); ok && ast.Unparen(c.Fun) == ast.Expr(p) && o.method(p.Sel.Name) {
					return true // v.M(...)
				}
			}
			bad("whose method value, field or method is not one that the model has (a copy of the pointer)")
		case *ast.BinaryExpr:
			if (p.Op == token.EQL || p.Op == token.NEQ) && (isNil(t.info, p.X) || isNil(t.info, p.Y)) {
				return true
			}
			bad("that is compared with another pointer")
		case *ast.AssignStmt:
			for _, l := range p.Lhs {
				if l == ast.Expr(x) {
					if len(p.Rhs) == 1 && o.init(p.Rhs[0]) && (p.Tok == token.DEFINE || p.Tok == token.ASSIGN) {
						return true
					}
					bad("that is given a pointer that is not new (another name of the pointer)")
					return true
				}
			}
			bad("that is copied to another variable (it would share the pointer)")
		case *ast.ValueSpec:
			for i, nm := range p.Names {
				if nm == x {
					if len(p.Values) == 0 || (len(p.Values) == 1 && o.init(p.Values[0])) || (len(p.Values) == len(p.Names) && o.init(p.Values[i])) {
						return true
					}
					bad("that is declared with a pointer that is not new (another name of the pointer)")
					return true
				}
			}
			bad("that is copied to another variable (it would share the pointer)")
		default:
			bad("that is copied, passed, returned, deferred or has its address taken (another name of the pointer would not see the change that the model gives only to this one)")
		}
		return true
	})
	return reason
}
