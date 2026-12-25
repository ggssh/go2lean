package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// Comparisons of a slice with nil (issue #928).
//
// The model has one empty slice, and Go has two: nil, and one that is not
// nil ([]int{}, make([]int, 0), s[:0]). So s == nil has a model only where
// the program shows which one an empty s is. Two facts about a slice do:
//
//   - nilIfEmpty: the slice is nil if it is empty. Then s == nil is
//     len(s) == 0. This is so for nil, a literal with elements, and
//     append(s, x);
//   - notNil: the slice is not nil. Then s == nil is false. This is so for
//     make, each literal, and a part of a slice that is not nil.
//
// A local variable has a fact if each value that the function gives it has
// it, and a result of a function of the package if each return gives a value
// that has it. The facts of the variables and the results depend on each
// other (a recursive function returns its own result), so all start as true,
// and nilFacts removes the ones that a value breaks until none changes. What
// stays is true of each value that a run of the program can make, by
// induction on the steps of the run.
//
// All other slices have no fact: a parameter, a field, an element, a
// variable of the package, a variable whose address the program takes, the
// result of a function value, an interface method, a //lean:trusted function
// or a function of another package. There an empty s can be nil or not, and
// s == nil is an input (inputs.go, issue #948): false if s has an element,
// and else a value that a proof does not know, new at each comparison
// (Std.sliceIsNil). So the proof holds for both empty slices. A contract, and
// a place that cannot read an input, have an error.

type nilFact int

const (
	nilIfEmpty nilFact = iota
	notNil
	numNilFacts
)

// nilResult is a result of a function of the package.
type nilResult struct {
	fn *types.Func
	i  int
}

// nilFacts are the facts about the slices of the package.
type nilFacts struct {
	// broken has the variables (*types.Var) and the results (nilResult)
	// that do not have the fact.
	broken [numNilFacts]map[any]bool
	// known has the variables and the results that the analysis follows.
	known map[any]bool
}

// nilValue is a value that a variable or a result gets: the expression e, or
// the result i of the call e if i >= 0. e is nil for the zero value, and other
// says that the analysis does not know the value.
type nilValue struct {
	to    any
	e     ast.Expr
	i     int
	other bool
}

func isSliceType(ty types.Type) bool {
	if ty == nil {
		return false
	}
	_, ok := ty.Underlying().(*types.Slice)
	return ok
}

// sliceNilFacts computes the facts, once.
func (t *translator) sliceNilFacts() *nilFacts {
	if t.nilFacts != nil {
		return t.nilFacts
	}
	nf := &nilFacts{known: map[any]bool{}}
	for i := range nf.broken {
		nf.broken[i] = map[any]bool{}
	}
	t.nilFacts = nf
	var values []nilValue
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				values = append(values, t.nilValuesIn(fd, nf)...)
				if docHas(fd.Doc, "//lean:trusted") {
					// The model does not have its body. showsHidden asks about its
					// variables.
					sig := t.funcObj(fd).Type().(*types.Signature)
					for i := range sig.Results().Len() {
						nf.known[nilResult{t.funcObj(fd), i}] = false
					}
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, v := range values {
			for fact := range numNilFacts {
				if !nf.broken[fact][v.to] && !t.nilValueHas(v, fact) {
					nf.broken[fact][v.to] = true
					changed = true
				}
			}
		}
	}
	return nf
}

// nilValuesIn gives the values that the local variables and the results of fd
// get, and adds them to nf.known.
func (t *translator) nilValuesIn(fd *ast.FuncDecl, nf *nilFacts) []nilValue {
	var out []nilValue
	info := t.info
	add := func(to any, e ast.Expr, i int) { out = append(out, nilValue{to: to, e: e, i: i}) }
	other := func(e ast.Expr) {
		if v := directRoot(info, e); v != nil {
			out = append(out, nilValue{to: v, other: true})
		}
	}
	// set is an assignment of the value to the variable or place l.
	set := func(l ast.Expr, e ast.Expr, i int) {
		id, ok := ast.Unparen(l).(*ast.Ident)
		if !ok {
			return // a field or an element: it has no fact
		}
		v, ok := info.Defs[id].(*types.Var)
		if ok {
			nf.known[v] = true
		} else if v, ok = info.Uses[id].(*types.Var); !ok {
			return
		}
		add(v, e, i)
	}
	fn, _ := info.Defs[fd.Name].(*types.Func)
	var results []*types.Var
	if fn != nil {
		sig := fn.Type().(*types.Signature)
		for i := 0; i < sig.Results().Len(); i++ {
			r := nilResult{fn, i}
			nf.known[r] = true
			if v := sig.Results().At(i); v.Name() != "" {
				// A named result starts as nil, and a deferred function can
				// set it after the return.
				results = append(results, v)
				nf.known[v] = true
				add(v, nil, -1)
				if v.Name() != "_" {
					out = append(out, nilValue{to: r, e: &ast.Ident{Name: v.Name()}, i: -2 - i})
				} else {
					add(r, nil, -1) // a return with no values gives nil
				}
			}
		}
	}
	lits := 0
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			if _, ok := stack[len(stack)-1].(*ast.FuncLit); ok {
				lits--
			}
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
		case *ast.AssignStmt:
			switch {
			case len(n.Lhs) == len(n.Rhs):
				for i, l := range n.Lhs {
					set(l, n.Rhs[i], -1)
				}
			default:
				for i, l := range n.Lhs {
					set(l, n.Rhs[0], i)
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				switch {
				case len(n.Values) == 0:
					set(id, nil, -1)
				case len(n.Values) == len(n.Names):
					set(id, n.Values[i], -1)
				default:
					set(id, n.Values[0], i)
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if e == nil {
					continue
				}
				if id, ok := ast.Unparen(e).(*ast.Ident); ok {
					if v, ok := info.Defs[id].(*types.Var); ok {
						out = append(out, nilValue{to: v, other: true})
						continue
					}
				}
				other(e)
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				other(n.X)
			}
		case *ast.SelectorExpr:
			// A method with a pointer receiver takes the address.
			if sel := info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
				if r := sel.Obj().(*types.Func).Type().(*types.Signature).Recv(); r != nil {
					if _, ok := r.Type().Underlying().(*types.Pointer); ok {
						other(n.X)
					}
				}
			}
		case *ast.ReturnStmt:
			if lits > 0 || fn == nil {
				return true
			}
			num := fn.Type().(*types.Signature).Results().Len()
			for i := 0; i < num && len(n.Results) > 0; i++ {
				e, k := n.Results[0], i
				if len(n.Results) == num {
					e, k = n.Results[i], -1
				}
				add(nilResult{fn, i}, e, k)
				if len(results) > 0 {
					add(results[i], e, k)
				}
			}
		}
		return true
	})
	return out
}

// nilValueHas tells if a value has the fact, by the facts that are not broken.
func (t *translator) nilValueHas(v nilValue, fact nilFact) bool {
	switch {
	case v.other:
		return false
	case v.e == nil:
		return fact == nilIfEmpty // the zero value
	case v.i <= -2:
		// The result of a function with named results: the variable.
		r := v.to.(nilResult)
		return t.nilKnown(r.fn.Type().(*types.Signature).Results().At(r.i), fact)
	case v.i >= 0:
		c, ok := ast.Unparen(v.e).(*ast.CallExpr)
		return ok && t.nilCallHas(c, v.i, fact)
	}
	return t.nilExprHas(v.e, fact)
}

// nilKnown tells if a variable or a result has the fact.
func (t *translator) nilKnown(to any, fact nilFact) bool {
	nf := t.sliceNilFacts()
	return nf.known[to] && !nf.broken[fact][to]
}

// nilCallHas tells if the result i of a call has the fact.
func (t *translator) nilCallHas(c *ast.CallExpr, i int, fact nilFact) bool {
	id := calleeIdent(c)
	if id == nil {
		return false
	}
	fn, ok := t.info.Uses[id].(*types.Func)
	return ok && t.nilKnown(nilResult{fn.Origin(), i}, fact)
}

// nilExprHas tells if the slice e has the fact.
func (t *translator) nilExprHas(e ast.Expr, fact nilFact) bool {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		switch o := t.info.Uses[e].(type) {
		case *types.Nil:
			return fact == nilIfEmpty
		case *types.Var:
			return isSliceType(o.Type()) && t.nilKnown(o, fact)
		}
	case *ast.CompositeLit:
		return isSliceType(t.info.TypeOf(e)) && (fact == notNil || len(e.Elts) > 0)
	case *ast.SliceExpr:
		// A part of a slice is nil only if the slice is nil, and can be empty.
		return fact == notNil && isSliceType(t.info.TypeOf(e.X)) && t.nilExprHas(e.X, fact)
	case *ast.CallExpr:
		if tv := t.info.Types[e.Fun]; tv.IsType() && len(e.Args) == 1 {
			// A conversion keeps the slice. []byte("") is not nil.
			switch from := t.info.TypeOf(e.Args[0]).Underlying().(type) {
			case *types.Slice:
				return t.nilExprHas(e.Args[0], fact)
			case *types.Basic:
				if from.Kind() == types.UntypedNil {
					return fact == nilIfEmpty
				}
			}
			return false
		}
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				switch b.Name() {
				case "append":
					// append(s) and append(s, b...) with an empty b give s.
					return !e.Ellipsis.IsValid() && len(e.Args) > 1 || t.nilExprHas(e.Args[0], fact)
				case "make":
					if !isSliceType(t.info.TypeOf(e)) {
						return false
					}
					if fact == notNil {
						return true
					}
					n := t.info.Types[e.Args[1]].Value
					return n != nil && constant.Sign(n) > 0
				}
				return false
			}
		}
		return t.nilCallHas(e, 0, fact)
	}
	return false
}

// sliceNilReason is the error of a comparison with nil in a contract that has
// no model.
const sliceNilReason = "comparison of a slice with nil where an empty slice can be nil or not nil: the model has one empty slice (it has the comparison for a local variable and the result of a function of the package whose values are all nil, make, a literal or an append to one of these; use len(s) == 0 if the two are the same to the program)"

// sliceNil translates s == nil (or s != nil, if not) for the slice s, one of
// the sides of e.
func (f *funcCtx) sliceNil(e *ast.BinaryExpr, s ast.Expr, not bool) string {
	t := f.t
	term := atom(f.value(s))
	if c, ok := sliceNilTerm(term, not, t.nilExprHas(s, nilIfEmpty), t.nilExprHas(s, notNil)); ok {
		return c
	}
	if where := f.noIO(); where != "" {
		t.unsupportedIn(e, "comparison of a slice with nil "+where+", where an empty slice can be nil or not nil: the model has one empty slice, and reads which one it is as an input, only in a function or a method that is called directly (use len(s) == 0 if the two are the same to the program)", issueLanguage)
	}
	c := "(← Std.sliceIsNil " + term + ")"
	if not {
		c = "(!" + c + ")"
	}
	return c
}

// nilInput tells if e compares a slice with nil where an empty slice can be
// nil or not: the comparison is an input.
func (t *translator) nilInput(e *ast.BinaryExpr) bool {
	s := e.X
	if isNil(t.info, s) {
		s = e.Y
	} else if !isNil(t.info, e.Y) {
		return false
	}
	ty := t.info.TypeOf(s)
	return isSliceType(ty) && !isNetBytes(ty) && !t.nilExprHas(s, nilIfEmpty) && !t.nilExprHas(s, notNil)
}

func sliceNilTerm(s string, not, ifEmpty, never bool) (string, bool) {
	switch {
	case ifEmpty && not:
		return "(" + s + ".size != 0)", true
	case ifEmpty:
		return "(" + s + ".size == 0)", true
	case never && not:
		// The slice is still evaluated: it can panic.
		return "(" + s + ".size == 0 || true)", true
	case never:
		return "(" + s + ".size == 0 && false)", true
	}
	return "", false
}
