package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
)

// A contract expression is a Go expression with these differences:
//
//   - Integer arithmetic is on mathematical integers: there is no overflow.
//     An int64 variable x is x.toInt in Lean.
//   - Go / and % truncate toward zero, so they are Int.tdiv and Int.tmod.
//   - In //lean:ensures, result is the result of the function. If the
//     function has more than one unnamed result, they are result0, result1, ….
//     Named results have their names.
//   - == on two conditions is "if and only if".
//
//   - forall i, j int :: e and exists i int :: e quantify over mathematical
//     integers. A quantifier extends to the end of its parentheses.
//   - a ==> b is "a implies b". It has the lowest precedence.
//   - old(e) is the value of e at the call. In //lean:ensures, a slice
//     parameter that the function writes is its final value.
//   - len(a), a[i] and perm(a, b) (a and b have the same elements) are
//     permitted on slices.
//   - p == nil and p != nil on pointers; p.f and *p read the value, or the
//     zero value if p is nil. length(p) is the number of nodes in a chain
//     of a struct type with one field that points to the same type.
//
// Contracts cannot call other functions.

type directive struct {
	kind string // requires, ensures, invariant, decreases
	text string
	pos  token.Pos
}

// cutDirective gives the kind and the text of a //lean:kind comment. The text
// can be a reason that go2lean does not read (//lean:trusted the reason), so
// each place that looks for a directive must use this one rule (issue #890).
func cutDirective(c *ast.Comment) (kind, text string, ok bool) {
	rest, ok := strings.CutPrefix(c.Text, "//lean:")
	kind, text, _ = strings.Cut(rest, " ")
	return kind, text, ok
}

// directives reads the //lean: lines of a comment group.
func (t *translator) directives(g *ast.CommentGroup) []directive {
	if g == nil {
		return nil
	}
	var out []directive
	for _, c := range g.List {
		kind, text, ok := cutDirective(c)
		if !ok {
			continue
		}
		t.used[g] = true
		// The expression starts after "//lean:kind ".
		pos := c.Pos() + token.Pos(len("//lean:")+len(kind)+1)
		out = append(out, directive{kind: kind, text: strings.TrimSpace(text), pos: pos})
	}
	return out
}

// contracts reads the //lean:requires and //lean:ensures lines of the
// function's doc comment, and translates them.
func (f *funcCtx) contracts() (requires, ensures []string) {
	t := f.t
	scope := t.info.Scopes[f.fd.Type]

	// The names of the results in contracts.
	res := f.sig.Results()
	resObjs := map[types.Object]string{}
	if res.Len() > 0 && res.At(0).Name() != "" {
		for i := 0; i < res.Len(); i++ {
			r := res.At(i)
			n := f.declare(r, r.Name(), i)
			f.results = append(f.results, r)
			f.resultNames = append(f.resultNames, n)
			resObjs[r] = n
		}
	} else {
		for i := 0; i < res.Len(); i++ {
			name := "result"
			if res.Len() > 1 {
				name = fmt.Sprintf("result%d", i)
			}
			n := f.declare(nil, name, i)
			f.resultNames = append(f.resultNames, n)
			if scope.Lookup(name) != nil {
				// A parameter has this name; contracts cannot name the result.
				continue
			}
			v := types.NewVar(token.NoPos, t.pkg, name, res.At(i).Type())
			scope.Insert(v)
			resObjs[v] = n
		}
	}

	for _, d := range t.directives(f.fd.Doc) {
		switch d.kind {
		case "requires", "ensures":
			s := f.specExpr(d, f.fd.Body.Lbrace, resObjs, false)
			if d.kind == "requires" {
				requires = append(requires, s)
			} else {
				ensures = append(ensures, s)
			}
		case "decreases":
			f.measure(d)
		case "trusted":
			f.trusted = true
		case "may_panic":
			f.mayPanic = true
		case "weak":
			// The contract says little on purpose (issue #186): go2lean
			// mutate does not test it. The model does not change.
			if d.text == "" {
				t.errorf(d.pos, "//lean:weak needs a reason: say why the contract says no more, as //lean:weak only the absence of a panic matters")
			}
		case "terminates":
			t.errorf(d.pos, "//lean:terminates is permitted only on a //lean:system function")
		case "always":
			t.errorf(d.pos, "//lean:always is permitted only on a //lean:system function")
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a function; use requires, ensures, decreases, trusted, may_panic or weak", d.kind)
		}
	} // A captured variable that a lifted function literal gets by its address
	// (closurelift.go) is never nil: each call shows it.
	if l := t.lifted[f.fd.Name.Name]; l != nil && f.sig.Recv() == nil {
		for _, p := range allParams(f.sig)[:len(l.ptrs)+l.vals] {
			if slices.Contains(l.ptrs, p.Name()) {
				requires = append(requires, f.paramNames[p]+" ≠ none")
			}
		}
	}

	return requires, ensures
}

// sliceNil translates s == nil, or s != nil if not, for a slice in a contract
// (slicenil.go).
func (c *specCtx) sliceNil(e ast.Expr, not bool) specVal {
	t := c.f.t
	var to any
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v, ok := c.info.Uses[id].(*types.Var); ok {
			to = v
			if name, isRes := c.res[v]; isRes {
				if i := slices.Index(c.f.resultNames, name); i >= 0 {
					to = nilResult{t.funcObj(c.f.fd), i}
				}
			}
		}
	}
	ifEmpty, never := to != nil && t.nilKnown(to, nilIfEmpty), to != nil && t.nilKnown(to, notNil)
	op := " = 0)"
	if not {
		op = " ≠ 0)"
	}
	switch {
	case ifEmpty:
		return specVal{s: "((" + atom(c.expr(e).s) + ".size : Int)" + op, kind: kProp}
	case never && not:
		return specVal{s: "True", kind: kProp}
	case never:
		return specVal{s: "False", kind: kProp}
	}
	c.errorf("%s", sliceNilReason)
	return specVal{s: "True", kind: kProp}
}

// loopContracts reads the //lean:invariant and //lean:decreases lines
// directly before a for loop.
func (f *funcCtx) loopContracts(s ast.Node, pos token.Pos, optionalDec bool) (invs []string, dec string) {
	t := f.t
	f.curLoop = s
	defer func() { f.curLoop = nil }()
	g := t.commentBefore(s)
	for _, d := range t.directives(g) {
		switch d.kind {
		case "invariant":
			invs = append(invs, f.specExpr(d, pos, nil, false))
		case "decreases":
			if dec != "" {
				t.errorf(d.pos, "a loop can have only one //lean:decreases")
			}
			dec = f.specExpr(d, pos, nil, true)
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a loop; use invariant or decreases", d.kind)
		}
	}
	if dec == "" && !optionalDec {
		t.errorf(s.Pos(), "a for loop needs a //lean:decreases comment, so that the proof shows that it terminates")
		dec = "0"
	}
	return invs, dec
}

// commentBefore finds the comment group that ends on the line before n.
func (t *translator) commentBefore(n ast.Node) *ast.CommentGroup {
	p := t.fset.Position(n.Pos())
	for _, file := range t.files {
		if t.fset.Position(file.Pos()).Filename != p.Filename {
			continue
		}
		for _, g := range file.Comments {
			if t.fset.Position(g.End()).Line == p.Line-1 {
				return g
			}
		}
	}
	return nil
}

// specExpr parses, type-checks and translates one contract expression.
// If measure is true, the expression is an integer termination measure and
// the result is a Nat; else it is a condition and the result is a Prop.
func (f *funcCtx) specExpr(d directive, scopePos token.Pos, resObjs map[types.Object]string, measure bool) string {
	t := f.t
	text, err := rewriteContract(d.text)
	if err != nil {
		return t.errorf(d.pos, "//lean:%s: %v", d.kind, err)
	}
	e, err := parser.ParseExpr(text)
	if err != nil {
		msg := err.Error()
		if el, ok := err.(scanner.ErrorList); ok && len(el) > 0 {
			msg = el[0].Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Uses:       map[*ast.Ident]types.Object{},
		Defs:       map[*ast.Ident]types.Object{},
		Scopes:     map[ast.Node]*types.Scope{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	if err := types.CheckExpr(t.fset, t.pkg, scopePos, e, info); err != nil {
		msg := err.Error()
		if te, ok := err.(types.Error); ok {
			msg = te.Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	if !t.checkStdUses(info.Uses, d.pos) {
		return "sorry"
	}
	sc := &specCtx{f: f, info: info, res: resObjs, d: d, bound: map[types.Object]string{},
		contract: d.kind == "requires" || d.kind == "ensures", ensures: d.kind == "ensures"}
	switch d.kind {
	case "requires":
		// The heap at the call: old(…) is the same heap.
		sc.heapNow, sc.heapOld = f.heapName, f.heapName
	case "ensures":
		sc.heapNow, sc.heapOld = f.heapName, f.heapOldName
	case "invariant":
		// The heap at each iteration, and the heap at the call, which the
		// model gets at the start of the function (let old_h ← get).
		sc.heapNow, sc.heapOld = "_h", "old_h"
	case "decreases":
		sc.heapNow = "_h"
	}
	v := sc.expr(e)
	if measure {
		if v.kind != kInt {
			return t.errorf(d.pos, "//lean:decreases needs an integer expression")
		}
		return atom(v.s) + ".toNat"
	}
	if v.kind != kProp {
		return t.errorf(d.pos, "//lean:%s needs a condition", d.kind)
	}
	return v.s
}

type specKind int

const (
	kProp specKind = iota
	kInt
	kSlice // a slice or a string: .size and .at!
	kMap
	kList // a list of addresses of a marked type (//lean:def): .length
	kOther
)

type specVal struct {
	s    string
	kind specKind
}

type specCtx struct {
	f     *funcCtx
	info  *types.Info
	res   map[types.Object]string
	d     directive
	bound map[types.Object]string // variables of quantifiers

	contract bool // requires or ensures: a parameter is its value at the call
	ensures  bool // a slice parameter that the function writes is its final value
	old      bool // in old(…)

	// The heap of a function in HeapM (issue #90): heapNow is the Lean name
	// of the heap that the contract reads, and heapOld the one that it reads
	// in old(…). Empty: the contract cannot read the heap.
	heapNow, heapOld string
	// raw: the expression is an argument of a //lean:def function, a value
	// of the model (defArg): typed keeps it as it is.
	raw bool
}

// heap gives the Lean name of the heap that a read of a node reads here:
// the heap now, or in old(…) the heap at the call. It records an error if
// the contract cannot read the heap.
func (c *specCtx) heap() (string, bool) {
	f := c.f
	if !f.heap {
		c.errorf("a contract that reads a //lean:heap node needs a function that uses the heap (this function runs in %s, with no heap)", strings.Trim(f.monad(), "()"))
		return "", false
	}
	if c.old {
		if c.heapOld == "" {
			c.errorf("old(…) of a //lean:heap node is not permitted here")
			return "", false
		}
		if c.heapOld == "old_h" {
			f.usesOldHeap = true
		}
		if c.contract {
			f.heapContract = true
		}
		return c.heapOld, true
	}
	if c.heapNow == "" {
		c.errorf("a read of a //lean:heap node is not permitted here")
		return "", false
	}
	if c.contract {
		f.heapContract = true
	}
	return c.heapNow, true
}

// name gives the Lean name of a variable in a contract.
func (c *specCtx) name(obj types.Object) (string, bool) {
	f := c.f
	if c.ensures && !c.old {
		for i, p := range f.inout {
			if p == obj {
				return f.finalNames[i], true
			}
		}
	}
	if c.contract || c.old {
		if n, ok := f.paramNames[obj]; ok {
			return n, true
		}
		if c.old {
			return "", false
		}
	}
	n, ok := f.names[obj]
	return n, ok
}

func (c *specCtx) errorf(format string, args ...any) specVal {
	return specVal{s: c.f.t.errorf(c.d.pos, "//lean:"+c.d.kind+": "+format, args...), kind: kOther}
}

// typed gives a variable or field of Go type ty as a contract value.
func (c *specCtx) typed(s string, ty types.Type) specVal {
	ty = c.f.t.substType(ty)
	if c.raw {
		return specVal{s: s, kind: kOther}
	}
	if isFloat(ty) {
		// Lean's = on Float is not IEEE equality, and a float is opaque.
		return c.errorf("a float in a contract (a proof knows no value or order of a float; use math.IsNaN and the like in the code)")
	}
	switch {
	case isBool(ty):
		return specVal{s: "(" + s + " = true)", kind: kProp}
	case isSigned(ty):
		return specVal{s: s + ".toInt", kind: kInt}
	case isInteger(ty):
		return specVal{s: "(" + s + ".toNat : Int)", kind: kInt}
	}
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Array:
		return specVal{s: s, kind: kSlice}
	case *types.Map:
		return specVal{s: s, kind: kMap}
	}
	if isString(ty) {
		return specVal{s: s, kind: kSlice}
	}
	return specVal{s: s, kind: kOther}
}

// readsArrayLen tells if e has len(a) for an array a. Go makes it a
// constant, but in the model an array is a Slice, and a contract such as
// len(cr.Delta) == 3 must state its size, not be true.
func (c *specCtx) readsArrayLen(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return !found
		}
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
			if b, ok := c.info.Uses[id].(*types.Builtin); ok && b.Name() == "len" {
				if _, ok := c.info.Types[call.Args[0]].Type.Underlying().(*types.Array); ok {
					found = true
				}
			}
		}
		return !found
	})
	return found
}

func (c *specCtx) expr(e ast.Expr) specVal {
	tv := c.info.Types[e]
	if tv.Value != nil && !c.readsArrayLen(e) {
		switch tv.Value.Kind() {
		case constant.Bool:
			if constant.BoolVal(tv.Value) {
				return specVal{s: "True", kind: kProp}
			}
			return specVal{s: "False", kind: kProp}
		case constant.Int:
			s := tv.Value.ExactString()
			if strings.HasPrefix(s, "-") {
				s = "(" + s + ")"
			}
			return specVal{s: s, kind: kInt}
		case constant.String:
			return specVal{s: stringLit(constant.StringVal(tv.Value)), kind: kSlice}
		}
		return c.errorf("unsupported constant")
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return c.expr(e.X)
	case *ast.Ident:
		obj := c.info.Uses[e]
		if _, ok := obj.(*types.Nil); ok {
			return specVal{s: "none", kind: kOther}
		}
		if n, ok := c.bound[obj]; ok {
			return specVal{s: n, kind: kInt}
		}
		if n, ok := c.res[obj]; ok {
			if c.old {
				return c.errorf("old cannot name the result")
			}
			return c.typed(n, obj.Type())
		}
		if v, ok := obj.(*types.Var); ok && c.d.kind == "decreases" && c.f.curLoop == nil && c.f.isNamedResult(v) {
			return c.errorf("the measure of a function is its value at the call, which has no result %s", e.Name)
		}
		if n, ok := c.name(obj); ok {
			return c.typed(n, obj.Type())
		}
		if l, _, ok := c.f.t.sentinelIn(c.info, e); ok {
			return specVal{s: l, kind: kOther}
		}
		if fld, ok := c.f.t.stateVars[obj]; ok {
			// A package-level variable that changes (issue #134): a field
			// of the heap here, or of the heap at the call in old(…).
			if !c.f.heap {
				return c.errorf("a contract that reads the package-level variable %s needs a function that reads or writes the variables that change (this function runs in %s, with no state)", e.Name, strings.Trim(c.f.monad(), "()"))
			}
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed(h+"."+fld, obj.Type())
		}
		if c.old {
			return c.errorf("old can name only parameters and package-level variables that change")
		}
		if p, ok := c.f.t.aliasPlace[obj]; ok {
			return c.errorf("%s is a name for %s, and a contract must name the place itself (docs/design/shared-memory.md 3.7)", e.Name, p)
		}
		return c.errorf("unknown name %s", e.Name)
	case *ast.IndexExpr:
		// The slice and the index are values of the contract language, also
		// in an argument of a //lean:def function (raw).
		raw := c.raw
		c.raw = false
		x, i := c.expr(e.X), c.expr(e.Index)
		c.raw = raw
		if mt, ok := c.info.Types[e.X].Type.Underlying().(*types.Map); ok {
			return c.typed(c.f.t.mapFind(atom(x.s), atom(c.mapKey(i, mt)), mt, nil), mt.Elem())
		}
		if x.kind != kSlice || i.kind != kInt {
			return c.errorf("unsupported index expression")
		}
		var elem types.Type = types.Typ[types.Byte] // a string
		switch u := c.info.Types[e.X].Type.Underlying().(type) {
		case *types.Slice:
			elem = u.Elem()
		case *types.Array:
			elem = u.Elem()
		}
		idx := atom(i.s) + ".toNat"
		if _, err := strconv.Atoi(i.s); err == nil {
			idx = "(Int.toNat " + i.s + ")" // 0.toNat is not a Lean term
		}
		return c.typed("("+atom(x.s)+".at! "+idx+")", elem)
	case *ast.SelectorExpr:
		sel, ok := c.info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			if l, _, ok := c.f.t.sentinelIn(c.info, e); ok {
				return specVal{s: l, kind: kOther}
			}
			// A constant variable of another package of the program.
			if v, ok := c.info.Uses[e.Sel].(*types.Var); ok && sel == nil && c.f.t.isDep(v.Pkg()) {
				l, _, why := c.f.t.depVarOf(v)
				if why != "" {
					return c.errorf("%s. %s", why, depVarFix(v))
				}
				return c.typed(l, v.Type())
			}
			return c.errorf("unsupported selector")
		}
		if isHeapPtr(c.info.Types[e.X].Type) {
			// A read of a node: the value at the address in the heap of
			// the contract, or the zero value if it is nil (Heap.at!).
			x := c.expr(e.X)
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed("(Heap.at! "+h+" "+atom(x.s)+")."+leanField(e.Sel.Name), sel.Type())
		}
		x := c.expr(e.X)
		base := atom(x.s)
		if _, isPtr := c.info.Types[e.X].Type.Underlying().(*types.Pointer); isPtr {
			// In a contract, a nil pointer reads as the zero value; guard it with p != nil.
			base = "(" + base + ".getD default)"
		}
		return c.typed(base+"."+modelField(sel.Recv(), e.Sel.Name), sel.Type())
	case *ast.StarExpr:
		if isHeapPtr(c.info.Types[e.X].Type) {
			x := c.expr(e.X)
			h, ok := c.heap()
			if !ok {
				return specVal{kind: kOther}
			}
			return c.typed("(Heap.at! "+h+" "+atom(x.s)+")", c.info.Types[e].Type)
		}
		x := c.expr(e.X)
		pt := c.info.Types[e.X].Type.Underlying().(*types.Pointer)
		return c.typed("("+atom(x.s)+".getD default)", pt.Elem())
	case *ast.UnaryExpr:
		x := c.expr(e.X)
		switch {
		case e.Op == token.NOT && x.kind == kProp:
			return specVal{s: "(¬ " + atom(x.s) + ")", kind: kProp}
		case e.Op == token.SUB && x.kind == kInt:
			return specVal{s: "(-" + atom(x.s) + ")", kind: kInt}
		case e.Op == token.ADD && x.kind == kInt:
			return x
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.BinaryExpr:
		x, y := c.expr(e.X), c.expr(e.Y)
		switch e.Op {
		case token.LAND, token.LOR:
			if x.kind != kProp || y.kind != kProp {
				return c.errorf("%s needs conditions", e.Op)
			}
			op := " ∧ "
			if e.Op == token.LOR {
				op = " ∨ "
			}
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.EQL, token.NEQ:
			// x == nil on an interface: the nil case of its sum type.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if id, ok := ast.Unparen(pair[1]).(*ast.Ident); ok {
					if _, isNil := c.info.Uses[id].(*types.Nil); isNil {
						nilName := ""
						if it := c.f.t.ifaceOf(c.info.Types[pair[0]].Type); it != nil {
							nilName = leanName(it.Name()) + ".nil"
						} else if isAny(c.info.Types[pair[0]].Type) {
							nilName = "GoAny.nil"
						}
						if nilName != "" {
							v := c.expr(pair[0])
							op := " = "
							if e.Op == token.NEQ {
								op = " ≠ "
							}
							return specVal{s: "(" + atom(v.s) + op + nilName + ")", kind: kProp}
						}
					}
				}
			}
			// err == ErrX: err is the sentinel ErrX.
			if isError(c.info.Types[e.X].Type) && isError(c.info.Types[e.Y].Type) {
				for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
					if _, id, ok := c.f.t.sentinelIn(c.info, pair[1]); ok {
						s := "(Err.isSentinel " + atom(c.expr(pair[0]).s) + " " + strconv.Quote(id) + " = true)"
						if e.Op == token.NEQ {
							s = "(¬ " + s + ")"
						}
						return specVal{s: s, kind: kProp}
					}
				}
				if !isNil(c.info, e.X) && !isNil(c.info, e.Y) {
					return c.errorf("== on two errors needs nil or a package-level variable with an errors.New value")
				}
			}
			// m == nil on a map: the map is nil.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if isNil(c.info, pair[1]) && isMap(c.info.Types[pair[0]].Type) {
					v := c.expr(pair[0])
					want := "false"
					if e.Op == token.NEQ {
						want = "true"
					}
					return specVal{s: "(" + atom(v.s) + ".live = " + want + ")", kind: kProp}
				}
			}
			// s == nil on a slice: a local variable, or a result of the function.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if isNil(c.info, pair[1]) && isSliceType(c.info.Types[pair[0]].Type) && !isNetBytes(c.info.Types[pair[0]].Type) {
					return c.sliceNil(pair[0], e.Op == token.NEQ)
				}
			}
			// f == nil on a function value: none.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if _, isFunc := c.info.Types[pair[0]].Type.Underlying().(*types.Signature); isFunc && isNil(c.info, pair[1]) {
					v := c.expr(pair[0])
					want := ".isNone"
					if e.Op == token.NEQ {
						want = ".isSome"
					}
					return specVal{s: "(" + atom(v.s) + want + " = true)", kind: kProp}
				}
			}
			switch {
			case x.kind == kProp && y.kind == kProp:
				s := "(" + atom(x.s) + " ↔ " + atom(y.s) + ")"
				if e.Op == token.NEQ {
					s = "(¬ " + s + ")"
				}
				return specVal{s: s, kind: kProp}
			case x.kind == y.kind:
				op := " = "
				if e.Op == token.NEQ {
					op = " ≠ "
				}
				return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
			}
			return c.errorf("== needs two values of the same kind")
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			op := map[token.Token]string{token.LSS: " < ", token.LEQ: " ≤ ", token.GTR: " > ", token.GEQ: " ≥ "}[e.Op]
			// Strings and cmp.Ordered type parameters: the order of Go
			// (GoOrdered in Lean).
			xt, yt := c.f.t.substType(c.info.Types[e.X].Type), c.f.t.substType(c.info.Types[e.Y].Type)
			if (isString(xt) && isString(yt)) || (isOrdered(xt) && isOrdered(yt)) {
				return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
			}
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers or strings", e.Op)
			}
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.ADD, token.SUB, token.MUL:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			return specVal{s: "(" + atom(x.s) + " " + e.Op.String() + " " + atom(y.s) + ")", kind: kInt}
		case token.QUO, token.REM:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			fn := "Int.tdiv"
			if e.Op == token.REM {
				fn = "Int.tmod"
			}
			return specVal{s: "(" + fn + " " + atom(x.s) + " " + atom(y.s) + ")", kind: kInt}
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.CallExpr:
		return c.call(e)
	}
	return c.errorf("unsupported expression")
}

func (c *specCtx) call(e *ast.CallExpr) specVal {
	// T(x) between integer types, where T holds each value of x: the value
	// does not change, so the contract value is the same integer.
	if tv := c.info.Types[e.Fun]; tv.IsType() && len(e.Args) == 1 {
		from, to := c.info.Types[e.Args[0]].Type, tv.Type
		// string(p) and Progress(s) for `type Progress string`, and the same
		// for bool (issue #113): a named type that is not a struct is an
		// abbrev of its underlying type, so the value is the same.
		if (isString(from) && isString(to)) || (isBool(from) && isBool(to)) {
			return c.expr(e.Args[0])
		}
		if !isInteger(from) || !isInteger(to) {
			return c.errorf("a conversion other than between integer types, between string types or between bool types")
		}
		fs, ts := isSigned(from), isSigned(to)
		fb, tb := intBits(from), intBits(to)
		if c.info.Types[e.Args[0]].Value == nil && !((fs == ts && fb <= tb) || (!fs && ts && fb < tb)) {
			return c.errorf("a conversion that can change the value (use a wider type)")
		}
		return c.expr(e.Args[0])
	}
	// A call of a //lean:def function: its Lean definition (defs.go).
	if fn := c.defFunc(e); fn != nil {
		return c.defCall(e, fn)
	}
	if isPkgFunc(c.info, e, "errors", "Is") {
		var target string
		switch {
		case isNil(c.info, e.Args[1]):
			target = "none"
		default:
			l, _, ok := c.f.t.sentinelIn(c.info, e.Args[1])
			if !ok {
				return c.errorf("the target of errors.Is must be nil or a package-level variable with an errors.New value")
			}
			target = l
		}
		return specVal{s: "(errorsIs " + atom(c.expr(e.Args[0]).s) + " " + target + " = true)", kind: kProp}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok {
		// A call of a standard library function with a model for contracts,
		// such as strings.Split(s, ":").
		if fn, ok := c.info.Uses[sel.Sel].(*types.Func); ok {
			if m, ok := c.f.t.stdModel(fn); ok && m.contract != "" {
				s := m.contract
				for _, a := range e.Args {
					if !isString(c.info.Types[a].Type) && !isByteSlice(c.info.Types[a].Type) {
						return c.errorf("%s needs string or []byte arguments in a contract", fn.Name())
					}
					s += " " + atom(c.expr(a).s)
				}
				return c.typed("("+s+")", fn.Type().(*types.Signature).Results().At(0).Type())
			}
		}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && (sel.Sel.Name == "Len" || sel.Sel.Name == "String") {
		// b.Len() and b.String() of a strings.Builder or a bytes.Buffer.
		if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 {
			if typ, ptr, ok := stateNamed(c.info.Types[sel.X].Type); ok {
				base := atom(c.expr(sel.X).s)
				if ptr {
					base = "(" + base + ".getD default)"
				}
				if sel.Sel.Name == "Len" {
					return specVal{s: "(" + base + ".data.size : Int)", kind: kInt}
				}
				return c.typed("(Std."+strings.ToLower(typ)+"String "+base+")", types.Typ[types.String])
			}
		}
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && sel.Sel.Name == "Load" {
		// c.Load() of an atomic.Int64 and the like: the value.
		if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 {
			if typ, ptr, ok := stateNamed(c.info.Types[sel.X].Type); ok && typ == "Atomic" && !ptr {
				return c.typed(atom(c.expr(sel.X).s), c.info.Types[e].Type)
			}
		}
	}
	// f(x) where f is a function parameter, or o.f(x) where f is a field
	// of a function type (issue #91): the value that it returns.
	if head, name, sig, ok := c.funcValue(e); ok {
		call, ok := c.funcApp(e, head, name, sig)
		if !ok {
			return specVal{kind: kOther}
		}
		if sig.Results().Len() != 1 {
			return c.errorf("a call of the function %s in a contract needs one result", name)
		}
		rt := sig.Results().At(0).Type()
		return c.typed("(GoM.valueD "+call+" "+atom(c.f.t.zero(rt, nil))+")", rt)
	}
	id, ok := ast.Unparen(e.Fun).(*ast.Ident)
	if !ok {
		return c.errorf("contracts cannot call functions")
	}
	if b, ok := c.info.Uses[id].(*types.Builtin); ok && b.Name() == "len" {
		x := c.expr(e.Args[0])
		if x.kind == kList {
			return specVal{s: "(" + atom(x.s) + ".length : Int)", kind: kInt}
		}
		if x.kind != kSlice && x.kind != kMap {
			return c.errorf("len needs a slice, a string or a map")
		}
		return specVal{s: "(" + atom(x.s) + ".size : Int)", kind: kInt}
	}
	switch id.Name {
	case "lean_forall", "lean_exists":
		fl, ok := e.Args[0].(*ast.FuncLit)
		if !ok || len(fl.Body.List) != 1 {
			return c.errorf("bad quantifier")
		}
		var binders []string
		for _, fld := range fl.Type.Params.List {
			for _, n := range fld.Names {
				obj := c.info.Defs[n]
				if obj == nil {
					// CheckExpr does not record Defs; find the object by scope.
					obj = c.info.Scopes[fl.Type].Lookup(n.Name)
				}
				if obj == nil || !isInteger(obj.Type()) {
					return c.errorf("a quantifier variable must be an integer")
				}
				// A Go quantifier hides an outer variable of the same name,
				// so the Lean binder can have the same name.
				ln := leanName(n.Name)
				c.bound[obj] = ln
				binders = append(binders, "("+ln+" : Int)")
			}
		}
		ret, ok := fl.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 1 {
			return c.errorf("bad quantifier")
		}
		body := c.expr(ret.Results[0])
		if body.kind != kProp {
			return c.errorf("a quantifier needs a condition")
		}
		q := "∀"
		if id.Name == "lean_exists" {
			q = "∃"
		}
		return specVal{s: "(" + q + " " + strings.Join(binders, " ") + ", " + strip(body.s) + ")", kind: kProp}
	case "lean_returns":
		call, ok := ast.Unparen(e.Args[0]).(*ast.CallExpr)
		if !ok {
			return c.errorf("returns needs a call of a function parameter, such as returns(f(x))")
		}
		head, name, sig, ok := c.funcValue(call)
		if !ok {
			return c.errorf("returns needs a call of a function parameter, such as returns(f(x))")
		}
		app, ok := c.funcApp(call, head, name, sig)
		if !ok {
			return specVal{kind: kOther}
		}
		return specVal{s: "(GoM.Returns " + app + ")", kind: kProp}
	case "lean_length":
		if tn := heapPtrElem(c.info.Types[e.Args[0]].Type); tn != nil {
			// The nodes of a list in the heap (issue #90): only as the
			// measure of a loop that walks it.
			id, _ := ast.Unparen(e.Args[0]).(*ast.Ident)
			if id == nil || c.d.kind != "decreases" {
				return c.errorf("length(p) of a //lean:heap pointer is permitted only in the //lean:decreases of a loop that walks a list, p = p.next (issue #90)")
			}
			s, ok := c.f.heapMeasure(c.info.Uses[id], tn, e)
			if !ok || !c.f.heap {
				return c.errorf("length(p) of a //lean:heap pointer needs a loop that steps by p = p.f, with p a variable of the function")
			}
			return specVal{s: s, kind: kInt}
		}
		pt, ok := c.info.Types[e.Args[0]].Type.Underlying().(*types.Pointer)
		if !ok {
			return c.errorf("length needs a pointer to a struct with one field that points to the same struct")
		}
		named, ok := pt.Elem().(*types.Named)
		if !ok {
			return c.errorf("length needs a pointer to a struct type")
		}
		x := c.expr(e.Args[0])
		return specVal{s: "(" + leanName(named.Obj().Name()) + ".chainLength " + atom(x.s) + " : Int)", kind: kInt}
	case "lean_implies":
		a, b := c.expr(e.Args[0]), c.expr(e.Args[1])
		if a.kind != kProp || b.kind != kProp {
			return c.errorf("==> needs conditions")
		}
		return specVal{s: "(" + atom(a.s) + " → " + atom(b.s) + ")", kind: kProp}
	case "lean_old":
		saved := c.old
		c.old = true
		v := c.expr(e.Args[0])
		c.old = saved
		return v
	case "lean_entry":
		// The value of a variable when the loop starts: saved before it.
		id, ok := ast.Unparen(e.Args[0]).(*ast.Ident)
		if !ok || c.d.kind != "invariant" {
			return c.errorf("entry(x) needs a variable, in a loop invariant")
		}
		obj := c.info.Uses[id]
		n, ok := c.f.names[obj]
		if !ok {
			return c.errorf("entry(x) needs a variable of the function")
		}
		saved := c.f.tmp(n + "_entry")
		c.f.line(c.f.loopInd, fmt.Sprintf("let %s := %s", saved, n))
		return c.typed(saved, obj.Type())
	case "lean_iterations":
		if c.f.rangeCounter == "" {
			return c.errorf("iterations() is permitted only in an invariant of a range loop")
		}
		return specVal{s: c.f.rangeCounter + ".toInt", kind: kInt}
	case "lean_has":
		mt, ok := c.info.Types[e.Args[0]].Type.Underlying().(*types.Map)
		if !ok {
			return c.errorf("has needs a map")
		}
		m, k := c.expr(e.Args[0]), c.expr(e.Args[1])
		return specVal{s: "(" + atom(m.s) + ".has " + atom(c.mapKey(k, mt)) + " = true)", kind: kProp}
	case "lean_decimal":
		if !isString(c.info.Types[e.Args[0]].Type) {
			return c.errorf("decimal needs a string")
		}
		return specVal{s: "(Strconv.decimal " + atom(c.expr(e.Args[0]).s) + ")", kind: kInt}
	case "lean_perm":
		a, b := c.expr(e.Args[0]), c.expr(e.Args[1])
		if a.kind != kSlice || b.kind != kSlice {
			return c.errorf("perm needs two slices")
		}
		return specVal{s: "(" + atom(a.s) + ".data.toList.Perm " + atom(b.s) + ".data.toList)", kind: kProp}
	}
	return c.errorf("contracts cannot call functions")
}

// funcValue gives the function that the call e of a contract calls, if it
// is a function value: a parameter or a variable f, or a field o.f of a
// function type (issue #91). head is its Lean term, and name its name in
// the messages.
func (c *specCtx) funcValue(e *ast.CallExpr) (head, name string, sig *types.Signature, ok bool) {
	switch x := ast.Unparen(e.Fun).(type) {
	case *ast.Ident:
		v, isVar := c.info.Uses[x].(*types.Var)
		if !isVar {
			return "", "", nil, false
		}
		sig, ok = v.Type().Underlying().(*types.Signature)
		if !ok {
			return "", "", nil, false
		}
		n, known := c.name(v)
		if !known {
			c.errorf("unknown name %s", v.Name())
			return "sorry", v.Name(), sig, true
		}
		return n, v.Name(), sig, true
	case *ast.SelectorExpr:
		s, isSel := c.info.Selections[x]
		if !isSel || s.Kind() != types.FieldVal {
			return "", "", nil, false
		}
		sig, ok = s.Type().Underlying().(*types.Signature)
		if !ok {
			return "", "", nil, false
		}
		return atom(c.expr(x).s), types.ExprString(x), sig, true
	}
	return "", "", nil, false
}

// funcApp translates the call e of the function value head (named name)
// to a GoM term (the call itself, not its value).
func (c *specCtx) funcApp(e *ast.CallExpr, head, name string, sig *types.Signature) (string, bool) {
	if sig.Params().Len() != len(e.Args) {
		c.errorf("wrong number of arguments in the call of %s", name)
		return "", false
	}
	s := "GoFunc.call" + strconv.Itoa(len(e.Args)) + " " + atom(head)
	if len(e.Args) > 4 {
		s = "(GoFunc.get " + atom(head) + ")"
	}
	for i, a := range e.Args {
		av := c.expr(a)
		pt := sig.Params().At(i).Type()
		switch av.kind {
		case kInt:
			s += " (" + c.f.t.leanType(pt, e) + ".ofInt " + atom(av.s) + ")"
		case kProp:
			s += " (decide " + atom(av.s) + ")"
		default:
			s += " " + atom(av.s)
		}
	}
	return "(" + s + ")", true
}

// mapKey gives a key of a map in a contract: an integer of the contract is
// a mathematical integer, so it becomes a value of the key type again.
func (c *specCtx) mapKey(k specVal, mt *types.Map) string {
	if k.kind == kInt {
		return "(" + c.f.t.leanType(mt.Key(), nil) + ".ofInt " + atom(k.s) + ")"
	}
	if k.kind == kProp {
		return "(decide " + atom(k.s) + ")"
	}
	return k.s
}

// hasIntType tells if the binders of a quantifier end in the name of an
// integer type ("i, j int", "c rune"). The type is for the Go type checker: a
// variable of the type rune can be the argument of a function of a rune. The
// quantifier is over the mathematical integers.
func hasIntType(binders string) bool {
	for _, ty := range []string{"int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "rune", "byte"} {
		if strings.HasSuffix(binders, " "+ty) {
			return true
		}
	}
	return false
}

// rewriteContract rewrites the contract syntax that is not Go into calls
// that go/types can check:
//
//	forall i, j int :: e   →  lean_forall(func(i, j int) bool { return e })
//	exists i int :: e      →  lean_exists(func(i int) bool { return e })
//	a ==> b                →  lean_implies(a, b)
//	old(e)                 →  lean_old(e)
//	perm(a, b)             →  lean_perm(a, b)
//	has(m, k)              →  lean_has(m, k)
//	entry(x)               →  lean_entry(x)
//	decimal(s)             →  lean_decimal(s)
//	returns(f(x))          →  lean_returns(f(x))
func rewriteContract(s string) (string, error) {
	s = strings.TrimSpace(s)
	// A quantifier at the top level extends to the end of s.
	if q, ok := quantifierAt(s, 0); ok {
		rest := s[len(q)+1:]
		k := indexOutsideLiterals(rest, "::")
		if k < 0 {
			return "", fmt.Errorf("%s needs ::", q)
		}
		binders, body := rest[:k], rest[k+2:]
		binders = strings.TrimSpace(binders)
		if !hasIntType(binders) {
			binders += " int"
		}
		b, err := rewriteContract(body)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("lean_%s(func(%s) bool { return %s })", q, binders, b), nil
	}
	// Split at the first top-level ==>, before a top-level quantifier.
	depth := 0
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		if depth != 0 {
			continue
		}
		if _, ok := quantifierAt(s, i); ok {
			a, err := rewriteGroups(s[:i])
			if err != nil {
				return "", err
			}
			b, err := rewriteContract(s[i:])
			if err != nil {
				return "", err
			}
			return a + b, nil
		}
		if strings.HasPrefix(s[i:], "==>") {
			a, err := rewriteContract(s[:i])
			if err != nil {
				return "", err
			}
			b, err := rewriteContract(s[i+3:])
			if err != nil {
				return "", err
			}
			return "lean_implies(" + a + ", " + b + ")", nil
		}
	}
	return rewriteGroups(s)
}

// rewriteGroups rewrites the inside of each parenthesized group, and the
// names old and perm. A string or rune literal is kept as it is.
func rewriteGroups(s string) (string, error) {
	var b strings.Builder
	for i := 0; i < len(s); {
		if e := literalEnd(s, i); e > i {
			b.WriteString(s[i:e])
			i = e
			continue
		}
		if s[i] == '(' {
			depth, j := 0, i
			for ; j < len(s); j++ {
				if e := literalEnd(s, j); e > j {
					j = e - 1
					continue
				}
				if s[j] == '(' {
					depth++
				} else if s[j] == ')' {
					depth--
					if depth == 0 {
						break
					}
				}
			}
			if j == len(s) {
				return "", fmt.Errorf("( without )")
			}
			inner, err := rewriteArgs(s[i+1 : j])
			if err != nil {
				return "", err
			}
			b.WriteString("(" + inner + ")")
			i = j + 1
			continue
		}
		for _, name := range contractFuncs {
			if strings.HasPrefix(s[i:], name+"(") && (i == 0 || (!isIdentByte(s[i-1]) && s[i-1] != '.')) {
				b.WriteString("lean_")
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String(), nil
}

// rewriteArgs rewrites each comma-separated part of the inside of a group.
func rewriteArgs(s string) (string, error) {
	var parts []string
	depth, start := 0, 0
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, s[start:])
	// A quantifier has commas in its binders: keep the part after it whole.
	for i, p := range parts {
		if _, ok := quantifierAt(strings.TrimSpace(p), 0); ok {
			parts = append(parts[:i], strings.Join(parts[i:], ","))
			break
		}
	}
	for i, p := range parts {
		r, err := rewriteContract(p)
		if err != nil {
			return "", err
		}
		parts[i] = r
	}
	return strings.Join(parts, ", "), nil
}

// contractFuncs are the functions that only contracts have.
var contractFuncs = []string{"old", "perm", "length", "has", "iterations", "entry", "decimal", "returns"}

// quantifierAt tells if s has "forall " or "exists " at i, as a word.
func quantifierAt(s string, i int) (string, bool) {
	for _, q := range []string{"forall", "exists"} {
		if strings.HasPrefix(s[i:], q+" ") && (i == 0 || !isIdentByte(s[i-1])) {
			return q, true
		}
	}
	return "", false
}

func isIdentByte(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// literalEnd tells where a Go string or rune literal that starts at s[i]
// ends: the index after its closing quote. An interpreted string or a rune
// can have escapes (\" and \\); a raw string ends at the next backquote.
// If no literal starts at i, it returns i. If the literal has no end, it
// returns len(s), and the Go parser reports the error.
func literalEnd(s string, i int) int {
	if i >= len(s) {
		return i
	}
	q := s[i]
	switch q {
	case '`':
		if k := strings.IndexByte(s[i+1:], '`'); k >= 0 {
			return i + 1 + k + 1
		}
		return len(s)
	case '"', '\'':
		for j := i + 1; j < len(s); j++ {
			switch s[j] {
			case '\\':
				j++
			case q:
				return j + 1
			}
		}
		return len(s)
	}
	return i
}

// indexOutsideLiterals is strings.Index, but it does not look inside string
// and rune literals.
func indexOutsideLiterals(s, sep string) int {
	for i := 0; i < len(s); i++ {
		if e := literalEnd(s, i); e > i {
			i = e - 1
			continue
		}
		if strings.HasPrefix(s[i:], sep) {
			return i
		}
	}
	return -1
}
