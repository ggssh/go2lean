package translate

import (
	"go/ast"
	"go/types"
)

// Range over a function (issue #68, #45). Go 1.23 calls the iterator with the
// body of the loop as its yield function, and the body changes the variables
// around it (n += v), so a function value of the model, which has the values
// of its variables, cannot be the body (PLAN.md 8.54).
//
// The iterators of the standard library that are the loop over a slice, a map
// or the pieces of a string are not that problem: each one yields the elements
// of a value in a fixed order, with no effect and no panic, and stops when
// the body stops. A loop over one of them is the same loop over the value, and
// has the model of that loop with its checks of the writes of the body:
//
//	for i, v := range slices.All(s)        for i, v := range s
//	for i, v := range slices.Backward(s)   the same slice range, with descending indices
//	for v := range slices.Values(s)        for _, v := range s
//	for k, v := range maps.All(m)          for k, v := range m
//	for k := range maps.Keys(m)            for k := range m
//	for v := range maps.Values(m)          for _, v := range m
//	for p := range strings.SplitSeq(s, x)  for _, p := range strings.Split(s, x)
//
// (also strings.SplitAfterSeq, FieldsSeq and FieldsFuncSeq). The rewrite is
// made on the syntax tree before any analysis, so that each check of a range
// loop sees the loop of Go that is equal to it.

// seqRange says how a call of an iterator becomes the range expression.
type seqRange struct {
	// keep: the iterator yields (index or key, value) pairs, so the
	// variables of the loop stay as they are. If not, the one variable of the
	// loop is the value, or the key for maps.Keys.
	keep bool
	// backward: the slice indices descend, but checks still see the original slice.
	backward bool
	// key: the one variable of the loop is the key of the map, not the value.
	key bool
	// call is the function that makes the same elements, in the same
	// package, and nil if the argument itself is the range expression.
	call string
}

var seqRanges = map[string]seqRange{
	"slices.All":            {keep: true},
	"slices.Backward":       {keep: true, backward: true},
	"slices.Values":         {},
	"maps.All":              {keep: true},
	"maps.Keys":             {key: true},
	"maps.Values":           {},
	"strings.SplitSeq":      {call: "Split"},
	"strings.SplitAfterSeq": {call: "SplitAfter"},
	"strings.FieldsSeq":     {call: "Fields"},
	"strings.FieldsFuncSeq": {call: "FieldsFunc"},
}

// rewriteSeqRanges rewrites the range loops over the iterators of seqRanges.
func (t *translator) rewriteSeqRanges() {
	t.backwardRanges = make(map[*ast.RangeStmt]bool)
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		ast.Inspect(f, func(n ast.Node) bool {
			if r, ok := n.(*ast.RangeStmt); ok {
				t.rewriteSeqRange(r)
			}
			return true
		})
	}
}

func (t *translator) rewriteSeqRange(r *ast.RangeStmt) {
	if _, ok := t.info.Types[r.X].Type.Underlying().(*types.Signature); !ok {
		return
	}
	c, ok := ast.Unparen(r.X).(*ast.CallExpr)
	if !ok || c.Ellipsis.IsValid() {
		return
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.opts.modules[fn.Pkg().Path()] != "" {
		return
	}
	sr, ok := seqRanges[fn.Pkg().Path()+"."+fn.Name()]
	if !ok {
		return
	}
	if r.Value != nil && !sr.keep {
		return // a Seq has at most one variable
	}
	if sr.call == "" {
		if len(c.Args) != 1 {
			return
		}
		if sr.backward {
			t.backwardRanges[r] = true
		}
		r.X = c.Args[0]
	} else {
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return
		}
		target := fn.Pkg().Scope().Lookup(sr.call)
		tf, ok := target.(*types.Func)
		if !ok {
			return
		}
		fun := &ast.SelectorExpr{X: sel.X, Sel: &ast.Ident{NamePos: sel.Sel.NamePos, Name: sr.call}}
		t.info.Uses[fun.Sel] = tf
		ftv := t.info.Types[c.Fun]
		ftv.Type = tf.Type()
		t.info.Types[fun] = ftv
		call := &ast.CallExpr{Fun: fun, Lparen: c.Lparen, Args: c.Args, Rparen: c.Rparen}
		res := tf.Type().(*types.Signature).Results().At(0).Type()
		ctv := t.info.Types[c]
		ctv.Type = res
		t.info.Types[call] = ctv
		r.X = call
	}
	// The one variable of a Seq is the key of the Go loop for maps.Keys, and
	// the value of the loop over the elements for the others.
	if !sr.keep && !sr.key {
		r.Key, r.Value = nil, r.Key
	}
}
