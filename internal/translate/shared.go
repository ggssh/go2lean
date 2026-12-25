package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The rules of the design for shared memory (docs/design/shared-memory.md)
// that would accept a use that the translator rejects now because two names
// can share memory. An Error of kind Unsupported about shared memory has one
// of them in Rule, so that go2lean needs can count the uses by the rule that
// accepts them (issue #84). The rule is a guess of a static check at the
// place of the error: it does not change what the translator accepts.
const (
	// RuleAlias: a new name for a known place (design 3.2), such as
	// p := &x, n := l.head or b := a[i:j].
	RuleAlias = "alias"
	// RuleBorrow: a place as the argument of a call (design 3.3), such as
	// sort.Ints(a[:k]), fill(s.items) or parse(&cfg).
	RuleBorrow = "borrow"
	// RuleMove: the first name is not used after the copy (design 3.4).
	RuleMove = "move"
	// RuleNoWrite: a copy where neither name is written (design 3.4).
	RuleNoWrite = "copy-not-written"
	// RuleSummary: the use needs a fact about a function (design 3.5): a
	// parameter that it keeps, or a result that is a place of a parameter.
	RuleSummary = "summary"
	// RuleListWalk: a pointer that walks a list (p = p.Next) in a function
	// that writes (design 3.6).
	RuleListWalk = "list-walk"
	// RuleHeap: two names that live on, or that the program chooses at run
	// time, for one value: level 2 of the design, a heap (design 4).
	RuleHeap = "level-2"
	// RuleNotShared: no memory is shared; the translation is missing, such
	// as c = append([]T(nil), a...).
	RuleNotShared = "not-shared"
	// RuleUnclassified: the check cannot tell which rule accepts the use,
	// or no rule of level 1 or 2 does (two slices of one array, both
	// written).
	RuleUnclassified = "unclassified"
)

// Rules are the rules of shared memory, in the order of the design, with a
// short text for go2lean needs.
var Rules = []struct{ Key, Text string }{
	{RuleAlias, "a new name for a known place (design 3.2)"},
	{RuleBorrow, "a place as the argument of a call (design 3.3)"},
	{RuleMove, "the first name is not used after the copy (design 3.4)"},
	{RuleNoWrite, "neither name is written (design 3.4)"},
	{RuleSummary, "a fact about the function: a kept parameter or a result that is a place of a parameter (design 3.5)"},
	{RuleListWalk, "a pointer that walks a list in a function that writes (design 3.6)"},
	{RuleHeap, "two names that live on or that the program chooses at run time: a heap (design 4)"},
	{RuleNotShared, "no shared memory: a translation that is missing"},
	{RuleUnclassified, "the check cannot tell, or no rule of the design accepts it"},
}

// unsupportedShared is unsupported for a use that is rejected because memory
// can be shared, with the rule of the design that would accept it.
func (t *translator) unsupportedShared(n ast.Node, what, rule string) string {
	s := t.unsupported(n, what)
	t.errs[len(t.errs)-1].Rule = rule
	return s
}

// sharedFacts are the facts about the body of a function that the rules
// use. They are computed one time for each function.
type sharedFacts struct {
	parent  map[ast.Node]ast.Node
	loops   []ast.Node                    // the for and range statements
	lits    []*ast.FuncLit                // the function literals
	mvals   []*ast.SelectorExpr           // the method values that are not called at once
	jumps   []*ast.BranchStmt             // break, continue and goto
	gotos   bool                          // the body has a goto
	odd     map[types.Object]bool         // variables that take a value not in sources
	uses    map[types.Object][]*ast.Ident // the uses of each variable
	inLit   map[*ast.Ident]bool           // uses in a function literal
	setOnly map[*ast.Ident]bool           // a use that is the left side of =
	sources map[types.Object][]ast.Expr   // the values given to each variable
	written map[types.Object]bool         // slices and maps whose memory is written

	freshLocals map[types.Object]bool // local pointers that hold only new pointers (see fresh)
	flow        *shareFlow            // the values of the variables (see placeResult)
}

func (f *funcCtx) facts() *sharedFacts {
	t := f.t
	if t.shared == nil {
		t.shared = map[*ast.FuncDecl]*sharedFacts{}
	}
	if s := t.shared[f.fd]; s != nil {
		return s
	}
	s := &sharedFacts{
		parent:  map[ast.Node]ast.Node{},
		uses:    map[types.Object][]*ast.Ident{},
		inLit:   map[*ast.Ident]bool{},
		setOnly: map[*ast.Ident]bool{},
		sources: map[types.Object][]ast.Expr{},
		written: map[types.Object]bool{},
		odd:     map[types.Object]bool{},
	}
	t.shared[f.fd] = s
	if f.fd.Body == nil {
		return s
	}
	obj := func(id *ast.Ident) types.Object {
		if o := t.info.Defs[id]; o != nil {
			return o
		}
		return t.info.Uses[id]
	}
	write := func(e ast.Expr) {
		if id, path := t.placeRoot(e); id != nil && path {
			if o := obj(id); o != nil {
				s.written[o] = true
			}
		}
	}
	var stack []ast.Node
	lits := 0
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if n == nil {
			if _, ok := stack[len(stack)-1].(*ast.FuncLit); ok {
				lits--
			}
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			s.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
			s.lits = append(s.lits, n)
		case *ast.SelectorExpr:
			// A method value reads its receiver when it is called, as a
			// function literal does (issue #91).
			if sel, ok := t.info.Selections[n]; ok && sel.Kind() == types.MethodVal {
				if c, ok := stack[len(stack)-2].(*ast.CallExpr); !ok || ast.Unparen(c.Fun) != n {
					s.mvals = append(s.mvals, n)
				}
			}
		case *ast.ForStmt:
			s.loops = append(s.loops, n)
		case *ast.BranchStmt:
			if n.Tok != token.FALLTHROUGH {
				s.jumps = append(s.jumps, n)
			}
			if n.Tok == token.GOTO {
				s.gotos = true
			}
		case *ast.Ident:
			if o, ok := t.info.Uses[n].(*types.Var); ok {
				s.uses[o] = append(s.uses[o], n)
				if lits > 0 {
					s.inLit[n] = true
				}
			}
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				write(l)
				id, ok := ast.Unparen(l).(*ast.Ident)
				if !ok {
					continue
				}
				if n.Tok == token.ASSIGN {
					s.setOnly[id] = true
				}
				if len(n.Lhs) != len(n.Rhs) {
					if o := obj(id); o != nil {
						s.odd[o] = true // x, ok := m[k]
					}
				}
				if len(n.Lhs) == len(n.Rhs) {
					if o := obj(id); o != nil {
						s.sources[o] = append(s.sources[o], n.Rhs[i])
					}
					// a = append(a, …) writes the memory of a.
					if c, ok := ast.Unparen(n.Rhs[i]).(*ast.CallExpr); ok && t.isBuiltinAppend(c) {
						if o := obj(id); o != nil {
							s.written[o] = true
						}
					}
				}
			}
		case *ast.ValueSpec:
			for i, v := range n.Values {
				if i < len(n.Names) {
					if o := obj(n.Names[i]); o != nil {
						s.sources[o] = append(s.sources[o], v)
					}
				}
			}
			if len(n.Values) > 0 && len(n.Values) != len(n.Names) {
				for _, id := range n.Names {
					if o := obj(id); o != nil {
						s.odd[o] = true
					}
				}
			}
		case *ast.RangeStmt:
			s.loops = append(s.loops, n)
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, ok := e.(*ast.Ident); ok {
					if o := obj(id); o != nil {
						s.odd[o] = true // a copy of an element
					}
				}
			}
		case *ast.IncDecStmt:
			write(n.X)
		case *ast.CallExpr:
			// append(a, …), and the functions that append, write the
			// memory of a past its length.
			if len(n.Args) > 0 && (t.isBuiltinAppend(n) || t.isStdAppend(n)) {
				if id, _ := t.placeRoot(n.Args[0]); id != nil {
					if o := obj(id); o != nil {
						s.written[o] = true
					}
				}
			}
			for _, a := range t.inoutArgs(n) {
				if id, _ := t.placeRoot(a); id != nil {
					if o := obj(id); o != nil {
						s.written[o] = true
					}
				}
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok && (b.Name() == "delete" || b.Name() == "copy" || b.Name() == "clear") {
					if r, _ := t.placeRoot(n.Args[0]); r != nil {
						if o := obj(r); o != nil {
							s.written[o] = true
						}
					}
				}
			}
		}
		return true
	})
	return s
}

// placeRoot gives the variable at the root of a place (x, x.f, x[i], *x,
// x[i:j], &x.f), and whether the place has a step after the root.
func (t *translator) placeRoot(e ast.Expr) (*ast.Ident, bool) {
	path := false
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return x, path
		case *ast.SelectorExpr:
			if sel, ok := t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
				if _, ok := t.info.Uses[x.Sel].(*types.Var); ok {
					return x.Sel, path // a variable of another package
				}
				return nil, false
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil, false
			}
			e = x.X
		default:
			return nil, false
		}
		path = true
	}
}

// rootVar gives the variable at the root of the place e, or nil.
func (f *funcCtx) rootVar(e ast.Expr) *types.Var {
	id, _ := f.t.placeRoot(e)
	if id == nil {
		return nil
	}
	o := f.t.info.Uses[id]
	if o == nil {
		o = f.t.info.Defs[id]
	}
	v, _ := o.(*types.Var)
	return v
}

func (f *funcCtx) isParamVar(v *types.Var) bool {
	_, ok := f.paramNames[v]
	return ok
}

// isLocalVar: a variable that the body declares.
func (f *funcCtx) isLocalVar(v *types.Var) bool {
	b := f.fd.Body
	return b != nil && v.Pos() >= b.Pos() && v.Pos() < b.End()
}

// isGlobalVar: a variable of a package.
func isGlobalVar(v *types.Var) bool {
	return v.Pkg() != nil && v.Parent() == v.Pkg().Scope()
}

// stmtOf gives the statement that holds n.
func (f *funcCtx) stmtOf(n ast.Node) ast.Node {
	s := f.facts()
	for p := n; p != nil; p = s.parent[p] {
		if _, ok := p.(ast.Stmt); ok {
			return p
		}
		if _, ok := p.(*ast.ValueSpec); ok {
			return p
		}
	}
	return n
}

// parentOf gives the node around n, with no parentheses.
func (f *funcCtx) parentOf(n ast.Node) ast.Node {
	s := f.facts()
	p := s.parent[n]
	for {
		if q, ok := p.(*ast.ParenExpr); ok {
			p = s.parent[q]
			continue
		}
		return p
	}
}

// walks tells whether the variable takes a step from its own place, as in
// p = p.Next, or takes the value of a variable that does.
func (f *funcCtx) walks(v *types.Var) bool {
	return f.walksN(v, 3)
}

func (f *funcCtx) walksN(v *types.Var, depth int) bool {
	if v == nil || depth == 0 {
		return false
	}
	for _, src := range f.facts().sources[v] {
		r := f.rootVar(src)
		if r == nil {
			continue
		}
		if _, path := f.t.placeRoot(src); r == v && path {
			return true
		}
		if r != v && f.walksN(r, depth-1) {
			return true
		}
	}
	return false
}

// places gives the number of different places (as text) that a variable
// takes, other than new values.
func (f *funcCtx) places(v *types.Var) int {
	seen := map[string]bool{}
	for _, src := range f.facts().sources[v] {
		switch x := ast.Unparen(src).(type) {
		case *ast.CallExpr, *ast.CompositeLit:
			continue
		case *ast.UnaryExpr:
			if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
				continue
			}
		case *ast.Ident:
			if _, ok := f.t.info.Uses[x].(*types.Nil); ok {
				continue
			}
		}
		seen[types.ExprString(src)] = true
	}
	return len(seen)
}

// ruleOfKept is the rule for a value of the variable v that goes into a
// place that lives on (a field, an element, a struct literal) at the
// statement at.
func (f *funcCtx) ruleOfKept(v *types.Var, at ast.Node) string {
	switch {
	case v == nil:
		return RuleUnclassified
	case !f.liveAfter(v, at) && f.isParamVar(v):
		return RuleSummary // a parameter that the function keeps
	case !f.liveAfter(v, at):
		return RuleMove
	}
	return RuleHeap
}

// ruleOfPtrCopy is the rule for a copy of the pointer r into lhs (nil if it
// is not an assignment) in a function that writes through a pointer.
func (f *funcCtx) ruleOfPtrCopy(r, lhs ast.Expr, at ast.Node) string {
	if _, ok := ast.Unparen(r).(*ast.CallExpr); ok {
		// The result is a place of an argument (issue #88): in level 1
		// the caller can only read through it (design 3.5).
		return RuleHeap
	}
	src := f.rootVar(r)
	if src != nil && f.walks(src) {
		return RuleListWalk
	}
	if lhs == nil {
		// An element of a struct literal.
		if _, path := f.t.placeRoot(r); !path {
			return f.ruleOfKept(src, at)
		}
		return RuleHeap
	}
	if id, ok := ast.Unparen(lhs).(*ast.Ident); ok {
		o := f.t.info.Defs[id]
		if o == nil {
			o = f.t.info.Uses[id]
		}
		v, _ := o.(*types.Var)
		switch {
		case v == nil:
			return RuleUnclassified
		case f.walks(v):
			return RuleListWalk
		case isGlobalVar(v):
			return RuleHeap // the second name lives after the function
		case f.places(v) > 1:
			return RuleHeap // the place is not the same on all paths
		case src != nil:
			return f.aliasRuleOf(v)
		}
		return RuleUnclassified
	}
	// A pointer that goes into a field or an element.
	if _, path := f.t.placeRoot(r); !path {
		return f.ruleOfKept(src, at)
	}
	return RuleHeap
}

// ruleOfAddr is the rule for &x, where x is not a composite literal.
func (f *funcCtx) ruleOfAddr(e *ast.UnaryExpr) string {
	x := f.rootVar(e.X)
	switch p := f.parentOf(e).(type) {
	case *ast.CallExpr, *ast.SelectorExpr:
		// An argument that the call writes is a borrow, which the
		// translator accepts (issue #85). An argument that the call only
		// reads is accepted if the function does not keep the pointer
		// (issue #88): else the rule says why.
		_, rule := f.lentArg(e)
		return rule
	case *ast.ReturnStmt:
		switch {
		case x == nil || isGlobalVar(x):
			return RuleHeap
		case f.isParamVar(x):
			return RuleSummary
		}
		return RuleMove // x is not used after the return
	case *ast.AssignStmt:
		for i, r := range p.Rhs {
			if ast.Unparen(r) == e && len(p.Lhs) == len(p.Rhs) {
				return f.ruleOfAddrTo(p.Lhs[i], x, p)
			}
		}
	case *ast.ValueSpec:
		for i, r := range p.Values {
			if ast.Unparen(r) == e && i < len(p.Names) {
				return f.ruleOfAddrTo(p.Names[i], x, p)
			}
		}
	case *ast.CompositeLit, *ast.KeyValueExpr:
		return f.ruleOfKept(x, f.stmtOf(e))
	}
	return RuleUnclassified
}

func (f *funcCtx) ruleOfAddrTo(lhs ast.Expr, x *types.Var, at ast.Node) string {
	id, ok := ast.Unparen(lhs).(*ast.Ident)
	if !ok {
		return f.ruleOfKept(x, at)
	}
	o := f.t.info.Defs[id]
	if o == nil {
		o = f.t.info.Uses[id]
	}
	v, _ := o.(*types.Var)
	switch {
	case v == nil:
		return RuleUnclassified
	case isGlobalVar(v):
		return RuleHeap
	case f.places(v) > 1:
		return RuleHeap
	}
	return f.aliasRuleOf(v)
}

// aliasRuleOf is the rule for an alias v that the translator does not
// rewrite (rewriteAliases): why it does not, or RuleAlias.
func (f *funcCtx) aliasRuleOf(v *types.Var) string {
	if r, ok := f.t.aliasRule[v]; ok {
		return r
	}
	return RuleAlias
}

// ruleOfView is the rule for n, a slice expression or a call whose result
// shares memory with its argument (bytes.TrimSpace), in a function that
// writes a slice. root is the slice that n shares memory with.
func (f *funcCtx) ruleOfView(n, root ast.Expr) string {
	t := f.t
	rv := f.rootVar(root)
	at := f.stmtOf(n)
	switch p := f.parentOf(n).(type) {
	case *ast.AssignStmt:
		for i, r := range p.Rhs {
			if ast.Unparen(r) != n || len(p.Lhs) != len(p.Rhs) {
				continue
			}
			lv := f.rootVar(p.Lhs[i])
			_, isID := ast.Unparen(p.Lhs[i]).(*ast.Ident)
			switch {
			case isID && lv != nil && lv == rv,
				types.ExprString(ast.Unparen(p.Lhs[i])) == types.ExprString(ast.Unparen(root)):
				return RuleMove // a = a[1:]: the old a has no other name
			case isID && lv != nil:
				return f.aliasRuleOf(lv)
			case isID:
				return RuleAlias
			}
			return f.ruleOfKeptView(rv, at)
		}
	case *ast.ValueSpec:
		for i, r := range p.Values {
			if ast.Unparen(r) == n && i < len(p.Names) {
				if v, ok := t.info.Defs[p.Names[i]].(*types.Var); ok {
					return f.aliasRuleOf(v)
				}
			}
		}
		return RuleAlias
	case *ast.CallExpr:
		if t.isBuiltinAppend(p) {
			if len(p.Args) > 0 && ast.Unparen(p.Args[0]) == n {
				return f.ruleOfAppendTo(p, rv, at)
			}
			return RuleAlias // the elements are read
		}
		for _, a := range t.inoutArgs(p) {
			if ast.Unparen(a) == n {
				// A borrow (issue #85) that the translator cannot write back.
				return RuleUnclassified
			}
		}
		return RuleAlias // a call that reads it
	case *ast.ReturnStmt:
		return f.ruleOfReturned(rv)
	case *ast.CompositeLit, *ast.KeyValueExpr:
		return f.ruleOfKeptView(rv, at)
	case *ast.RangeStmt, *ast.IndexExpr, *ast.SliceExpr, *ast.BinaryExpr, *ast.ExprStmt:
		return RuleAlias
	}
	return RuleUnclassified
}

// ruleOfKeptView is the rule for a part of the slice v that goes into a
// field, an element or a struct literal.
func (f *funcCtx) ruleOfKeptView(v *types.Var, at ast.Node) string {
	switch {
	case v == nil:
		return RuleUnclassified
	case f.isParamVar(v):
		return RuleSummary
	case f.isLocalVar(v) && !f.liveAfter(v, at):
		return RuleMove
	}
	return RuleUnclassified
}

// ruleOfReturned is the rule for a return of a slice that shares memory with
// the variable v.
func (f *funcCtx) ruleOfReturned(v *types.Var) string {
	return f.ruleOfReturnedN(v, 3)
}

func (f *funcCtx) ruleOfReturnedN(v *types.Var, depth int) string {
	switch {
	case v == nil || isGlobalVar(v) || depth == 0:
		return RuleUnclassified
	case f.isParamVar(v):
		return RuleSummary // the result is a place of a parameter
	case !f.isLocalVar(v):
		return RuleUnclassified
	}
	// A local: follow its values to a parameter, or to new memory.
	rule := RuleMove
	for _, src := range f.facts().sources[v] {
		r := f.rootVar(src)
		if r == nil || r == v {
			continue
		}
		switch f.ruleOfReturnedN(r, depth-1) {
		case RuleSummary:
			rule = RuleSummary
		case RuleUnclassified:
			return RuleUnclassified
		}
	}
	return rule
}

// ruleOfPtrReturn is the rule for a return of a pointer that is not new.
func (f *funcCtx) ruleOfPtrReturn(r ast.Expr) string {
	if ix, ok := ast.Unparen(r).(*ast.IndexExpr); ok {
		if _, isMap := f.t.info.Types[ix.X].Type.Underlying().(*types.Map); isMap {
			return RuleHeap // a node in a map
		}
	}
	v := f.rootVar(r)
	switch {
	case v == nil:
		return RuleUnclassified
	case isGlobalVar(v):
		return RuleHeap
	case f.walks(v):
		return RuleListWalk
	}
	return f.ruleOfReturned(v)
}

// ruleOfSliceCopy is the rule for a copy of the slice or map variable r into
// lhs (nil for a struct literal) at the statement at.
func (f *funcCtx) ruleOfSliceCopy(r, lhs ast.Expr, at ast.Node) string {
	src := f.rootVar(r)
	if src == nil {
		return RuleUnclassified
	}
	if !f.liveAfter(src, at) {
		if f.isParamVar(src) {
			return RuleSummary // the caller must not use it again
		}
		return RuleMove
	}
	if lhs == nil {
		// In a struct literal: the struct can be written later.
		if !f.facts().written[src] {
			return RuleNoWrite
		}
		return RuleUnclassified
	}
	if _, isID := ast.Unparen(lhs).(*ast.Ident); !isID {
		return RuleUnclassified
	}
	dst := f.rootVar(lhs)
	if dst != nil && !f.facts().written[src] && !f.facts().written[dst] {
		return RuleNoWrite
	}
	return RuleUnclassified
}

// ruleOfAppendTo is the rule for append(src, …) whose result shares memory
// with src, with src not the same as the variable that takes the result.
func (f *funcCtx) ruleOfAppendTo(call *ast.CallExpr, src *types.Var, at ast.Node) string {
	if len(call.Args) == 0 {
		return RuleUnclassified
	}
	if newSlice(f.t, call.Args[0]) {
		return RuleNotShared
	}
	// The variable that takes the result.
	var dst *types.Var
	switch p := f.parentOf(call).(type) {
	case *ast.AssignStmt:
		for i, r := range p.Rhs {
			if ast.Unparen(r) == call && len(p.Lhs) == len(p.Rhs) {
				dst = f.rootVar(p.Lhs[i])
			}
		}
	case *ast.ValueSpec:
		for i, r := range p.Values {
			if ast.Unparen(r) == call && i < len(p.Names) {
				if v, ok := f.t.info.Defs[p.Names[i]].(*types.Var); ok {
					dst = v
				}
			}
		}
	case *ast.ReturnStmt:
		return f.ruleOfReturned(src)
	}
	switch {
	case src == nil:
		return RuleUnclassified
	case dst == src && f.isParamVar(src):
		return RuleSummary // a = append(a[:i], …) on a parameter
	case dst == src:
		return RuleMove
	case !f.liveAfter(src, at) && f.isParamVar(src):
		return RuleSummary
	case !f.liveAfter(src, at):
		return RuleMove
	case dst != nil && !f.facts().written[src] && !f.facts().written[dst]:
		return RuleNoWrite
	}
	return RuleUnclassified
}

// ruleOfAppend is the rule for a call of append (or of a function that
// appends) whose result can share memory with its first argument.
func (f *funcCtx) ruleOfAppend(call *ast.CallExpr) string {
	if len(call.Args) == 0 {
		return RuleUnclassified
	}
	return f.ruleOfAppendTo(call, f.rootVar(call.Args[0]), f.stmtOf(call))
}

// newSlice: an expression that makes a slice that nothing else has: nil, a
// literal, a conversion of nil, make, or a[:0:0].
func newSlice(t *translator, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return true
	case *ast.Ident:
		_, ok := t.info.Uses[x].(*types.Nil)
		return ok
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			return len(x.Args) == 1 && newSlice(t, x.Args[0])
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "make" {
				return true
			}
		}
	case *ast.SliceExpr:
		if x.Slice3 && x.Max != nil {
			if tv, ok := t.info.Types[x.Max]; ok && tv.Value != nil && tv.Value.String() == "0" {
				return true
			}
		}
	}
	return false
}

// truncated: a slice expression x[:i] that can end before x does, so an
// append to it writes elements of x (issue #977). x[i:] ends where x ends,
// and an append to x[:i:i] makes a new slice.
func truncated(t *translator, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			return truncated(t, x.Args[0])
		}
	case *ast.SliceExpr:
		if x.High == nil {
			return truncated(t, x.X)
		}
		return !x.Slice3 || !t.sameBound(x.High, x.Max)
	}
	return false
}

// sameBound: two bounds that are the same constant or the same variable.
func (t *translator) sameBound(a, b ast.Expr) bool {
	if u, v := t.info.Types[a].Value, t.info.Types[b].Value; u != nil && v != nil {
		return u.ExactString() == v.ExactString()
	}
	x, ok := ast.Unparen(a).(*ast.Ident)
	y, ok2 := ast.Unparen(b).(*ast.Ident)
	return ok && ok2 && t.info.Uses[x] != nil && t.info.Uses[x] == t.info.Uses[y]
}

// ruleOfSameArg is the rule for the same slice or pointer two times in one
// call: a borrow if the call writes neither, else no rule of level 1.
func (f *funcCtx) ruleOfSameArg(call *ast.CallExpr, v types.Object) string {
	for _, a := range f.t.inoutArgs(call) {
		if r := f.rootVar(a); r != nil && types.Object(r) == v {
			return RuleUnclassified
		}
	}
	return RuleBorrow
}

// viewRoot gives the variable whose memory a view shares: the root of a
// slice expression, the argument of a call such as bytes.TrimSpace, or the
// variable itself.
func (f *funcCtx) viewRoot(e ast.Expr) *types.Var {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		return f.rootVar(f.aliasArg(x))
	case *ast.IndexExpr:
		return f.viewRoot(x.X)
	}
	return f.rootVar(e)
}

// aliasArg gives the argument whose memory the result of an alias call
// shares: the receiver of b.Bytes(), else the first argument.
func (f *funcCtx) aliasArg(c *ast.CallExpr) ast.Expr {
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := f.t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			if fn := f.t.callee(c); fn != nil && regexpByteViews[fn.Name()] && len(c.Args) > 0 {
				if recv := fn.Type().(*types.Signature).Recv(); recv != nil && isRegexpType(recv.Type()) {
					return c.Args[0] // the input shares memory with the result, not the regexp
				}
			}
			return sel.X
		}
	}
	if len(c.Args) > 0 {
		return c.Args[0]
	}
	return c
}

// copyOK tells whether the rule of a copy of a slice or a map is one that
// the translator accepts (issue #87): a move, or a copy where neither name
// is written. The checks of copies (localCopies, sharedCopies,
// checkStores) follow the copy after it, and reject a write that the other
// name sees.
func copyOK(rule string) bool {
	return rule == RuleMove || rule == RuleNoWrite
}

// localView tells whether the view e, which ruleOfView or ruleOfKeptView
// call a move, is one that the translator accepts (issue #87): a part of a
// slice (not of an array or a string) in a local or in a field or an
// element (not of a variable of the package), or a local that holds one. A
// parameter is an error: a = a[1:] on a parameter that the function writes
// gives the caller the part, and Go writes the caller's slice.
func (f *funcCtx) localView(e ast.Expr) bool {
	t := f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.SliceExpr:
		if _, ok := t.typeOf(x.X).Underlying().(*types.Slice); !ok {
			return false
		}
		r := f.rootVar(x.X)
		if r == nil || isGlobalVar(r) {
			return false
		}
		if isIdent(x.X) {
			return f.isLocalVar(r) // a = a[1:]
		}
		return true // p.items = p.items[1:]
	case *ast.Ident:
		v, _ := t.info.Uses[x].(*types.Var)
		return v != nil && f.isLocalVar(v)
	}
	return false
}

func isIdent(e ast.Expr) bool {
	_, ok := ast.Unparen(e).(*ast.Ident)
	return ok
}

// appendDecl tells whether the call of append is the value of a new
// variable: b := append(a, v) or var b = append(a, v).
func (f *funcCtx) appendDecl(c *ast.CallExpr) bool {
	switch p := f.parentOf(c).(type) {
	case *ast.AssignStmt:
		return p.Tok == token.DEFINE && len(p.Lhs) == len(p.Rhs)
	case *ast.ValueSpec:
		return len(p.Names) == len(p.Values)
	}
	return false
}

// ownsMemory tells whether each value of the local v is new memory: the
// zero value, a literal, make, the result of a call that shares no
// argument (findResShares; bytes.TrimSpace shares its argument), a move of
// another such local, and v itself after append or a slice expression (v =
// append(v, x), v = v[1:]). A value of a range, of a tuple, of a parameter,
// a field or an element is not.
func (f *funcCtx) ownsMemory(v *types.Var) bool {
	return f.ownsN(v, 4)
}

func (f *funcCtx) ownsN(v *types.Var, depth int) bool {
	t := f.t
	s := f.facts()
	if depth == 0 || v == nil || !f.isLocalVar(v) || s.odd[v] {
		return false
	}
	for _, src := range s.sources[v] {
		e := ast.Unparen(src)
		for {
			if se, ok := e.(*ast.SliceExpr); ok {
				e = ast.Unparen(se.X)
				continue
			}
			if c, ok := e.(*ast.CallExpr); ok && t.isBuiltinAppend(c) && len(c.Args) > 0 {
				e = ast.Unparen(c.Args[0])
				continue
			}
			break
		}
		if newSlice(t, e) {
			continue
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if t.resultShares(x) {
				return false
			}
			continue
		case *ast.Ident:
			w, _ := t.info.Uses[x].(*types.Var)
			if w == v || f.ownsN(w, depth-1) {
				continue
			}
		}
		return false
	}
	return true
}

// isNamedResult tells whether v is a named result of the function.
func (f *funcCtx) isNamedResult(v *types.Var) bool {
	if f.fd == nil || f.fd.Type.Results == nil {
		return false
	}
	for _, fl := range f.fd.Type.Results.List {
		for _, id := range fl.Names {
			if f.t.info.Defs[id] == v {
				return true
			}
		}
	}
	return false
}
