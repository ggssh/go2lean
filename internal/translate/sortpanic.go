package translate

import (
	"go/ast"
	"go/types"
)

// checkSortLess rejects, in a function with //lean:may_panic, a sort with a
// less or cmp function, and a use of a function that reaches one (issue
// #668).
//
// The models of these sorts (Std.sortSlice, Std.sortSliceStable and the
// sorts of slices) call the function on each pair of elements, (x, x)
// included, and panic if one of those calls panics. Go calls it only on the
// pairs that its algorithm compares. Without //lean:may_panic the proof shows
// that no call of the model panics, so no call of Go panics either, and the
// contract is sound. With //lean:may_panic the postcondition is proved for
// the returns only: the model panics where Go returns, and a contract could
// prove false.
func (f *funcCtx) checkSortLess() {
	if !docHas(f.fd.Doc, "//lean:may_panic") || f.fd.Body == nil {
		return
	}
	t := f.t
	for _, s := range t.lessSorts(f.fd.Body) {
		t.unsupportedFix(s.node, "a call of "+s.name+" with a less or cmp function in a function with //lean:may_panic",
			"the model of "+s.name+" calls the less or cmp function on each pair of elements and panics if one call panics, but Go calls it only on the pairs that it compares, so the model can panic where Go returns, and //lean:may_panic would let a contract prove a false postcondition (issue #668)",
			"Move the sort into a function without //lean:may_panic: its proof shows that no call of the less or cmp function panics")
	}
	t.sortTainted()
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, u := range t.capUsesIn(n) {
			if t.sortReaches(u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" in a function with //lean:may_panic, which reaches a sort with a less or cmp function",
					u.Name()+" (or a function that it uses) sorts with a less or cmp function; the model calls that function on each pair of elements and panics if one call panics, but Go calls it only on the pairs that it compares, so the model can panic where Go returns, and //lean:may_panic would let a contract prove a false postcondition (issue #668)",
					"Do not use it in a function with //lean:may_panic")
				break
			}
		}
		return true
	})
}

// lessSortFuncs are the sorts whose model calls the less or cmp function on
// each pair of elements (checkPairs in lean/Go2Lean/Funcs.lean). sort.Sort
// and sort.Stable call the Less method of their argument.
var lessSortFuncs = map[string]bool{
	"sort.Slice": true, "sort.SliceStable": true, "sort.Sort": true, "sort.Stable": true,
	"slices.SortFunc": true, "slices.SortStableFunc": true,
	"slices.SortedFunc": true, "slices.SortedStableFunc": true,
}

// lessSort is a use of a function of lessSortFuncs.
type lessSort struct {
	node ast.Node
	name string // sort.Slice
}

// lessSorts gives the uses in n of a function of lessSortFuncs, called or
// not, except a call of sort.Sort or sort.Stable on a value of
// sort.IntSlice, sort.StringSlice or sort.Float64Slice (or sort.Reverse of
// one), whose Less cannot panic.
func (t *translator) lessSorts(n ast.Node) []lessSort {
	var out []lessSort
	safe := map[*ast.Ident]bool{}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if id := identOf(ast.Unparen(n.Fun)); id != nil && len(n.Args) == 1 && t.stdSortSafe(n.Args[0]) {
				if name := t.lessSortName(id); name == "sort.Sort" || name == "sort.Stable" {
					safe[id] = true
				}
			}
		case *ast.Ident:
			if name := t.lessSortName(n); name != "" && !safe[n] {
				out = append(out, lessSort{n, name})
			}
		}
		return true
	})
	return out
}

// lessSortName gives the name of the function of lessSortFuncs that id
// uses, or "".
func (t *translator) lessSortName(id *ast.Ident) string {
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg() == t.pkg {
		return ""
	}
	if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
		return ""
	}
	name := fn.Pkg().Path() + "." + fn.Name()
	if !lessSortFuncs[name] {
		return ""
	}
	return name
}

// stdSortSafe tells whether e, the argument of sort.Sort, is of type
// sort.IntSlice, sort.StringSlice or sort.Float64Slice, or sort.Reverse of
// one of these: their Less cannot panic.
func (t *translator) stdSortSafe(e ast.Expr) bool {
	e = ast.Unparen(e)
	if c, ok := e.(*ast.CallExpr); ok && len(c.Args) == 1 && t.isSortReverse(c.Fun) {
		return t.stdSortSafe(c.Args[0])
	}
	n, ok := types.Unalias(t.typeOf(e)).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "sort" {
		return false
	}
	switch n.Obj().Name() {
	case "IntSlice", "StringSlice", "Float64Slice":
		return true
	}
	return false
}

// sortTainted computes, once, the functions of the package that reach a
// sort that lessSorts finds (see taintFrom).
func (t *translator) sortTainted() {
	if t.sortTaint != nil {
		return
	}
	t.sortTaint = t.taintFrom(func(n ast.Node) bool { return len(t.lessSorts(n)) > 0 }, t.sortDepTainted)
}

// sortReaches tells whether the declaration u reaches a sort that lessSorts
// finds.
func (t *translator) sortReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.sortDepTainted(u)
	}
	return t.sortTaint[u]
}

// sortDepTainted tells whether u, a function of another package of the
// program, reaches a sort that lessSorts finds.
func (t *translator) sortDepTainted(u types.Object) bool {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return false
	}
	m := t.depModelOf(f)
	return m.err == nil && m.sortTaint[funcKey(f)]
}

// sortTaintNames gives the functions of the package that reach a sort with
// a less or cmp function, by funcKey, for the packages that use it (see
// depModel).
func (t *translator) sortTaintNames() map[string]bool {
	t.sortTainted()
	out := map[string]bool{}
	for obj := range t.sortTaint {
		if f, ok := obj.(*types.Func); ok {
			out[funcKey(f)] = true
		}
	}
	return out
}
