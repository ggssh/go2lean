package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// return append((*p)[i:], v), where the function gives *p back to the caller
// (the Kit findCycle, claim #987):
//
//	func cycle(stack *[]string, name string) []string {
//		for i, n := range *stack {
//			if n == name {
//				return append((*stack)[i:], name)
//			}
//		}
//		return nil
//	}
//
// The append writes past the length of *p, so *p does not change, and
// nothing in the function reads the memory after the return. The model gives
// a new slice. In Go the result shares the memory of *p, and it is longer:
// the summaries of the function (findResShares, funcPairs and growth) tell
// the caller, whose checks reject a write that one of the names sees.

// returnedAppend tells whether c is such an append.
func (f *funcCtx) returnedAppend(c *ast.CallExpr) bool {
	t := f.t
	if !t.isBuiltinAppend(c) || c.Ellipsis.IsValid() || len(c.Args) < 2 {
		return false
	}
	ret, ok := f.parentOf(c).(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 || f.fd == nil || f.litOf(c) != nil || hasDefer(f.fd.Body) {
		return false
	}
	se, ok := ast.Unparen(c.Args[0]).(*ast.SliceExpr)
	if !ok || truncated(t, se) {
		return false
	}
	// The place is *p, for a parameter p that the caller gets back.
	star, ok := ast.Unparen(se.X).(*ast.StarExpr)
	if !ok {
		return false
	}
	id, ok := ast.Unparen(star.X).(*ast.Ident)
	if !ok {
		return false
	}
	p, ok := t.info.Uses[id].(*types.Var)
	if !ok || !slices.Contains(f.inout, types.Object(p)) {
		return false
	}
	// The elements hold no memory: the result has copies of them.
	st, ok := t.typeOf(se.X).Underlying().(*types.Slice)
	if !ok || mayHold(st.Elem()) {
		return false
	}
	// Go evaluates the slice expression and the values before the append.
	for _, a := range c.Args {
		if hasCall(t.info, a) {
			return false
		}
	}
	return true
}

// returnedPart tells whether se is the part of *p of a returnedAppend.
func (f *funcCtx) returnedPart(se *ast.SliceExpr) bool {
	c, ok := f.parentOf(se).(*ast.CallExpr)
	return ok && f.returnedAppend(c) && ast.Unparen(c.Args[0]) == se
}
