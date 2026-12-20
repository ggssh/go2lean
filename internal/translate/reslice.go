package translate

import (
	"go/ast"
	"go/types"
)

// checkReslice rejects, in a function with //lean:may_panic, a slice
// expression on a slice whose upper bound is not the length (issue #400).
//
// Go allows s[:n] with len(s) < n <= cap(s) and the model has no capacity,
// so the model panics where Go returns a slice. A panic is permitted by
// //lean:may_panic, and then the postcondition is proved for the returns
// only: a contract could prove "result == 99" about a function that returns
// 3. Without //lean:may_panic the proof must show that the model does not
// panic, and then Go does not panic either, so the contract is sound.
func (f *funcCtx) checkReslice() {
	if !docHas(f.fd.Doc, "//lean:may_panic") || f.fd.Body == nil {
		return
	}
	t := f.t
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		se, ok := n.(*ast.SliceExpr)
		if !ok {
			return true
		}
		if _, ok := t.typeOf(se.X).Underlying().(*types.Slice); !ok {
			return true // a string or an array: the capacity is the length
		}
		bound := se.High
		if se.Slice3 {
			bound = se.Max
		}
		if bound == nil || t.isLenOf(bound, se.X) || t.isZeroConst(bound) {
			return true
		}
		t.unsupportedFix(se, "a slice expression with an upper bound that can be more than the length, in a function with //lean:may_panic",
			"Go allows an upper bound up to cap(s) and the model has no capacity, so the model panics where Go returns, and //lean:may_panic would let a contract prove a false postcondition (issue #400)",
			"Move the slice expression into a function without //lean:may_panic, with a //lean:requires line that bounds it by len(s), or use len(s) as the upper bound")
		return true
	})
}

// isLenOf tells whether e is len(x), with no call inside x.
func (t *translator) isLenOf(e, x ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || hasCall(t.info, x) {
		return false
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if _, ok := t.info.Uses[id].(*types.Builtin); !ok || id.Name != "len" {
		return false
	}
	return types.ExprString(ast.Unparen(c.Args[0])) == types.ExprString(ast.Unparen(x))
}

// isZeroConst tells whether e is the constant 0.
func (t *translator) isZeroConst(e ast.Expr) bool {
	tv, ok := t.info.Types[e]
	return ok && tv.Value != nil && tv.Value.String() == "0"
}
