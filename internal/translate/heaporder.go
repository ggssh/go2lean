package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// checkHeapOrder rejects a statement that reads a field of a //lean:heap node and
// calls a function that writes the field (issue #1031): Go does not say if the
// read in p.n + inc(p) is before the call, and the model would fix one order. It
// is checkStateOrder for the heap. The reads in the arguments of the call are
// before it, and the two sides of && and || have an order.
func (t *translator) checkHeapOrder(fd *ast.FuncDecl) {
	if fd.Body == nil || len(t.heapEff) == 0 {
		return
	}
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false // checkHeapUses rejects the heap in it
		}
		stack = append(stack, n)
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil {
			return true
		}
		eff := t.heapEff[fn.Origin()]
		if eff == nil || len(eff.writes) == 0 {
			return true
		}
		if read, field := t.heapReadBeside(stack, eff); read != nil {
			if field == "*" {
				field = "a field"
			} else {
				field = "the field " + field
			}
			t.unsupportedFix(read, "a read of the heap in a statement that calls a function that writes the same field",
				fmt.Sprintf("a read of %s in a statement that calls %s, which writes %s of a node: Go does not say which is first", types.ExprString(read), fn.Name(), field),
				"Read the field in a statement of its own.")
		}
		return true
	})
}

// heapReadBeside gives a read of a field that eff writes, in the statement of the
// call at the end of the stack, that has no order with the call.
func (t *translator) heapReadBeside(stack []ast.Node, eff *heapEffect) (read ast.Expr, field string) {
	written := t.writtenField(stack)
	for i := len(stack) - 2; i >= 0; i-- {
		parent, child := stack[i], stack[i+1]
		if b, ok := parent.(*ast.BinaryExpr); ok && (b.Op == token.LAND || b.Op == token.LOR) {
			continue
		}
		ast.Inspect(parent, func(m ast.Node) bool {
			if read != nil || m == nil || m == child {
				return false
			}
			if m != parent {
				if _, ok := m.(ast.Stmt); ok {
					return false
				}
			}
			var x ast.Expr
			f := "*"
			switch m := m.(type) {
			case *ast.FuncLit:
				return false
			case *ast.SelectorExpr:
				x, f = m.X, m.Sel.Name
			case *ast.StarExpr:
				x = m.X
			default:
				return true
			}
			tn := heapPtrElem(t.typeOf(x))
			if tn == nil || m == parent || slices.Contains(written, m) {
				// next(p).n reads n after the call.
				return true
			}
			w := eff.writes[tn.Obj()]
			if w[f] || w["*"] || f == "*" && len(w) > 0 {
				read, field = m.(ast.Expr), f
			}
			return true
		})
		if _, ok := parent.(ast.Stmt); ok || read != nil {
			break
		}
	}
	return read, field
}

// writtenField gives the places p.f and *p that the assignment around the call at
// the end of the stack writes and does not read: the target of p.f = v or
// p.f.g = v, not of p.f += v or p.f[i] = v.
func (t *translator) writtenField(stack []ast.Node) []ast.Node {
	var out []ast.Node
	for i := len(stack) - 1; i >= 0; i-- {
		if _, ok := stack[i].(ast.Stmt); !ok {
			continue
		}
		as, ok := stack[i].(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN {
			return nil
		}
		for _, l := range as.Lhs {
			for e := ast.Unparen(l); e != nil; {
				switch x := e.(type) {
				case *ast.SelectorExpr:
					e = ast.Unparen(x.X)
					if t.isHeapPtrExpr(x.X) {
						out, e = append(out, x), nil
					}
				case *ast.StarExpr:
					out, e = append(out, x), nil
				default:
					e = nil
				}
			}
		}
		return out
	}
	return nil
}
