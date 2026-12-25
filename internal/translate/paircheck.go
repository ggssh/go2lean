package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// pairCheck is what checkPairs needs to give the errors of a body.
type pairCheck struct {
	f      *funcCtx
	lc     *localCopies
	all    []writeAt
	writes map[ast.Node][]writeAt // by the statement
	seen   map[token.Position]bool
	lit    bool
}

const (
	pairWrite = "a write to memory that has a second name"
	pairWhy   = "in Go the write is seen through both names, and the model writes only one of two copies (use one name, or copy the memory)"
)

// checkPairs rejects the writes of a body to memory with two names that the
// other checks of copies do not follow (issue #913): two results of a call,
// two fields of a literal, or two copies of one place. writes are the writes
// of the body, and seen the positions that have an error.
func (f *funcCtx) checkPairs(lc *localCopies, writes []writeAt, seen map[token.Position]bool) {
	t := f.t
	body := lc.body
	c := &pairCheck{f: f, lc: lc, all: writes, writes: map[ast.Node][]writeAt{}, seen: seen}
	for _, w := range writes {
		c.writes[w.at] = append(c.writes[w.at], w)
	}
	fd := f.fd
	var sig *types.Signature
	var ft *ast.FuncType
	var fn *types.Func
	var inout []int
	if fd != nil && body == fd.Body {
		sig, ft, fn = f.sig, fd.Type, t.funcObj(fd)
		inout = t.inout[fn]
	} else {
		c.lit = true
		find := func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if n.Body == body {
					sig, _ = t.typeOf(n).(*types.Signature)
					ft = n.Type
				}
			case *ast.FuncDecl:
				// The Less method of a sort type, as a function literal.
				if n.Body == body {
					sig, _ = t.info.Defs[n.Name].Type().(*types.Signature)
					ft = n.Type
				}
			}
			return sig == nil
		}
		for _, file := range t.files {
			ast.Inspect(file, find)
		}
		if sig == nil {
			t.unsupportedShared(body, "a function body that the check of shared memory does not find", RuleHeap)
			return
		}
	}
	fl := t.newPairFlow(body, sig, ft, inout)
	// The body of a trusted function has no model: only its summary counts.
	// Nor is there a second error for a body that has one.
	if fd != nil && docHas(fd.Doc, "//lean:trusted") || f.hasError(body) {
		fl.run(t.globalPairs())
		f.checkFuncPairs(fl, fn, c)
		return
	}
	fl.check = c
	fl.run(t.globalPairs())
	f.checkFuncPairs(fl, fn, c)
	fl.checkPacked()
}

// hasError tells whether the translation has an error in the body.
func (f *funcCtx) hasError(body *ast.BlockStmt) bool {
	from, to := f.t.fset.Position(body.Pos()), f.t.fset.Position(body.End())
	for _, e := range f.t.errs {
		if e.Pos.Filename == from.Filename && e.Pos.Offset >= from.Offset && e.Pos.Offset < to.Offset {
			return true
		}
	}
	return false
}

// checkPacked rejects a call of a variadic function that writes the memory
// behind the elements of its ... parameter, as func Set(a ...*T) { a[0].n =
// 5 } does: Go puts the arguments in a new slice, but the memory behind them
// is that of the caller, and the model does not give it back.
func (fl *pairFlow) checkPacked() {
	t := fl.t
	ast.Inspect(fl.body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false // checked on its own
		}
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil {
			return true
		}
		k := packedParam(c, fn)
		if k < 0 || !fl.writesArg(c, k) || !t.deepWrites(fn, k) {
			return true
		}
		for _, a := range c.Args[min(fn.Type().(*types.Signature).Params().Len()-1, len(c.Args)):] {
			pos := t.fset.Position(a.Pos())
			if v := fl.value(a); (len(v.leaves) > 0 || len(v.rels) > 0) && !fl.check.seen[pos] {
				fl.check.seen[pos] = true
				t.unsupportedShared(a, "an argument of a ... parameter, where the function writes the memory behind the argument: in Go the caller sees the write, and the model loses it (give the function a slice, f(a...), or a parameter of its own)", RuleSummary)
			}
		}
		return true
	})
}

// writes checks the writes of the statement at in the state before it.
func (fl *pairFlow) writes(at ast.Node, s shareState) {
	if fl.check == nil || fl.quiet > 0 || s == nil {
		return
	}
	c := fl.check
	for _, w := range c.writes[at] {
		fl.write(w, s, false)
	}
	// A function literal can run at any time after this statement: its
	// writes to the memory of a variable around it.
	inspectHead(at, func(n ast.Node) {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return
		}
		for _, w := range c.all {
			if !in(lit.Body, w.at) {
				continue
			}
			if r := c.f.rootVar(w.e); r == nil && w.call || r != nil && !in(lit, posNode(r.Pos())) {
				fl.write(w, s, true)
			}
		}
	})
}

// inspectHead visits the expressions of the statement n that run before the
// statements in it.
func inspectHead(n ast.Node, visit func(ast.Node)) {
	ast.Inspect(n, func(m ast.Node) bool {
		if m == nil {
			return false
		}
		if _, ok := m.(*ast.BlockStmt); ok {
			return false
		}
		if st, ok := m.(ast.Stmt); ok && m != n {
			_ = st
			return false
		}
		visit(m)
		_, lit := m.(*ast.FuncLit)
		return !lit
	})
}

// write checks the write w in the state s. later: it can run at any time
// after s.
func (fl *pairFlow) write(w writeAt, s shareState, later bool) {
	c := fl.check
	t := fl.t
	p, ok := fl.writePlace(w.e)
	var v shareVal
	if w.call {
		v = fl.value(w.e)
		pos := t.fset.Position(w.n.Pos())
		_, part := ast.Unparen(w.e).(*ast.SliceExpr)
		for _, l := range v.leaves {
			if l.srcLong && (!part || truncated(t, w.e)) && !c.seen[pos] {
				// f(x[:1]): the append writes x[1] (issue #980).
				c.seen[pos] = true
				t.unsupportedShared(w.n, "a part of a slice given to a function that appends to it: in Go the append writes the elements of "+fl.name(l.src)+" after the part, and the model writes only a copy (copy the part)", RuleSummary)
			}
		}
	}
	if !ok {
		if !w.call {
			return
		}
		// An argument that is a literal or the result of a call: the
		// memory is that of its parts (issue #980).
		for _, l := range v.leaves {
			w.level = deepLevels
			fl.writeTo(l.src, w, s, later)
		}
		s.lookup().shares(v, func(r sharePair) {
			if pos := t.fset.Position(w.n.Pos()); (!w.appends || r.aLong || r.bLong) && !c.seen[pos] {
				c.seen[pos] = true
				t.unsupportedShared(w.n, pairWrite+" in the same argument: "+pairWhy, RuleHeap)
			}
		})
		return
	}
	fl.writeTo(p, w, s, later)
}

// writeTo checks the write w to the memory of the place p.
func (fl *pairFlow) writeTo(p sharePlace, w writeAt, s shareState, later bool) {
	c := fl.check
	f := c.f
	t := fl.t
	pos := t.fset.Position(w.n.Pos())
	if c.seen[pos] {
		return
	}
	call, isCall := w.n.(ast.Expr)
	isCall = isCall && w.elem && (!w.appends || w.call) && !isPlaceWrite(w)
	if c, ok := call.(*ast.CallExpr); ok && fl.t.isBuiltinAppend(c) {
		isCall = false // append reads its arguments before it writes
	}
	for _, r := range s.sortedOf(p.v) {
		for _, r := range []sharePair{r, r.flip()} {
			if r.a.v != p.v || !comparablePaths(r.a.path, p.path) {
				continue
			}
			// The write reaches the memory past a, not only a itself.
			if n := refSteps(r.a.path); n > w.level || n == w.level && !r.cell {
				continue
			}
			if w.appends && !r.bLong {
				continue // only a longer slice sees an append
			}
			u := r.b.v
			switch g, ghost := fl.ghostOf[u]; {
			case ghost && fl.inout[fl.params[g]]:
				// The memory of the parameter that the caller gets back.
				continue
			case ghost && fl.params[g] == p.v && !w.appends && !w.call:
				// The other checks have the writes of a parameter that the
				// caller does not get back. They do not have p.a =
				// append(p.a, v) after a cut of p.a, which writes an element
				// that the caller has (issue #980).
				continue
			case ghost, later, isGlobalVar(u):
			case fl.inout[u]:
				// The caller gets it back.
			case isCall && in(w.at, call) && usesVar(t, w.at, u):
				// The call can read it.
			case u.Pos() == token.NoPos:
				continue // the value of a range: checkRangeValue
			case !f.liveAfter(u, w.at):
				continue
			}
			c.seen[pos] = true
			name := fl.name(r.b)
			if g, ghost := fl.ghostOf[u]; ghost && fl.params[g] == p.v {
				name = "the " + name + " of the caller"
			}
			t.unsupportedShared(w.n, pairWrite+", "+name+": "+pairWhy, RuleHeap)
			return
		}
	}
}

// isPlaceWrite: the write is an assignment, not a call.
func isPlaceWrite(w writeAt) bool {
	_, assign := w.at.(*ast.AssignStmt)
	_, inc := w.at.(*ast.IncDecStmt)
	return (assign || inc) && w.n == w.e
}

func usesVar(t *translator, n ast.Node, v *types.Var) bool {
	found := false
	ast.Inspect(n, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok && t.info.Uses[id] == v {
			found = true
		}
		return !found
	})
	return found
}

// name gives a place as text, for an error.
func (fl *pairFlow) name(p sharePlace) string {
	var b strings.Builder
	b.WriteString(p.v.Name())
	for _, s := range p.path {
		switch {
		case s == "*":
		case isIndexStep(s):
			b.WriteString("[…]")
		default:
			b.WriteString(s)
		}
	}
	return b.String()
}

// checkGlobals rejects an assignment that gives a variable of the package
// memory with another name.
func (fl *pairFlow) checkGlobals(s shareState, dests map[int]pairDest, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 || s == nil {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	for _, i := range slices.Sorted(maps.Keys(dests)) {
		d := dests[i]
		if !isGlobalVar(d.at.v) || c.seen[pos] || isIOReader(fl.typeAt(d.at)) {
			continue // the model of an io.Reader has no memory (checkReaderState)
		}
		for _, r := range s.sortedOf(d.at.v) {
			for _, r := range []sharePair{r, r.flip()} {
				if r.a.v != d.at.v || !comparablePaths(r.a.path, d.at.path) {
					continue
				}
				u := r.b.v
				if _, ghost := fl.ghostOf[u]; !ghost && !isGlobalVar(u) && !fl.inout[u] && !c.f.liveAfter(u, at) {
					continue
				}
				if c.seen[pos] {
					continue
				}
				c.seen[pos] = true
				fl.t.unsupportedShared(at, "a variable of the package gets memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model has two copies (store a new value)", RuleHeap)
			}
		}
	}
}

// checkLeave rejects a parameter that the caller gets back with memory that
// has a second name.
func (fl *pairFlow) checkLeave(s shareState, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	if _, end := at.(*ast.BlockStmt); end && !c.lit {
		at = c.f.fd.Name // a literal can be outside all functions, with no fd
		pos = fl.t.fset.Position(at.Pos())
	}
	for _, r := range s.sorted() {
		for _, r := range []sharePair{r, r.flip()} {
			if !fl.inout[r.a.v] || c.seen[pos] {
				continue
			}
			u := r.b.v
			g, ghost := fl.ghostOf[u]
			if ghost && fl.params[g] == r.a.v {
				continue // its own memory
			}
			if !ghost && !fl.inout[u] && !isGlobalVar(u) {
				continue
			}
			if !isGlobalVar(u) && (fl.onlyParam(r) || fl.isFunc(r.a) || fl.isFunc(r.b)) {
				continue // only for some types T, or the variables that a function value reads: the caller checks its writes (stores)
			}
			c.seen[pos] = true
			fl.t.unsupportedShared(at, "the parameter "+fl.name(r.a)+", which the caller gets back, holds memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model gives the caller two copies (store a new value)", RuleHeap)
		}
	}
}

func (fl *pairFlow) isFunc(p sharePlace) bool {
	ty := fl.typeAt(p)
	if ty == nil {
		return false
	}
	_, ok := ty.Underlying().(*types.Signature)
	return ok
}

// onlyParam tells whether the memory of the pair r is in values whose type is
// a type parameter.
func (fl *pairFlow) onlyParam(r sharePair) bool {
	return r.param || !r.cell && !fl.holdsNow(r.a) && !fl.holdsNow(r.b)
}

// holdsNow tells whether the value at p holds memory for each type that a
// type parameter can stand for.
func (fl *pairFlow) holdsNow(p sharePlace) bool {
	ty := fl.typeAt(p)
	if ty == nil {
		return true
	}
	_, param := types.Unalias(ty).(*types.TypeParam)
	return !param && fl.holds(ty)
}

// checkFuncPairs rejects a function whose results share memory with each
// other where the caller does not know the function: a function literal, a
// function or a method used as a value, and a method that an interface can
// call.
func (f *funcCtx) checkFuncPairs(fl *pairFlow, fn *types.Func, c *pairCheck) {
	t := f.t
	const what = " whose results share memory with each other: the caller cannot know it, and the model gives it two copies (return a copy of the memory)"
	reject := func(at ast.Node, s string) {
		if pos := t.fset.Position(at.Pos()); !c.seen[pos] {
			c.seen[pos] = true
			t.unsupportedShared(at, s+what, RuleSummary)
		}
	}
	if c.lit {
		if _, _, ok := selfShares(fl.sum); ok {
			reject(fl.body, "a function literal")
		}
		return
	}
	calls := map[ast.Expr]bool{}
	use := func(id *ast.Ident) {
		g, ok := t.info.Uses[id].(*types.Func)
		if !ok || calls[id] || g.Pkg() == nil {
			return
		}
		if sum, ok := t.shareSumOf(g); ok {
			if _, _, ok := selfShares(sum); ok {
				reject(id, "the function value "+id.Name)
			}
		}
	}
	scan := func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				fun := ast.Unparen(n.Fun)
				switch x := fun.(type) {
				case *ast.IndexExpr:
					fun = ast.Unparen(x.X)
				case *ast.IndexListExpr:
					fun = ast.Unparen(x.X)
				}
				calls[fun] = true
				if sel, ok := fun.(*ast.SelectorExpr); ok {
					calls[sel.Sel] = true
				}
			case *ast.Ident:
				use(n)
			}
			return true
		})
	}
	scan(f.fd.Body)
	if fn == nil {
		return
	}
	if t.shareSums == nil {
		return
	}
	if sum, _ := t.shareSums.of(fn); sum == nil {
		return
	} else if _, _, ok := selfShares(sum); !ok {
		return
	}
	if f.fd.Recv != nil && t.interfaceMethod(fn.Name()) {
		reject(f.fd.Name, "a method that an interface can call,")
	}
	// A function value in the declaration of a variable of the package.
	for _, file := range t.files {
		for _, d := range file.Decls {
			if gd, ok := d.(*ast.GenDecl); ok {
				ast.Inspect(gd, func(n ast.Node) bool {
					if call, ok := n.(*ast.CallExpr); ok {
						calls[ast.Unparen(call.Fun)] = true
					}
					if id, ok := n.(*ast.Ident); ok && !calls[id] && t.info.Uses[id] == fn {
						reject(f.fd.Name, "a function used as a value,")
					}
					return true
				})
			}
		}
	}
}

// interfaceMethod tells whether an interface that the package can see has a
// method with this name.
func (t *translator) interfaceMethod(name string) bool {
	if t.ifaceNames == nil {
		t.ifaceNames = map[string]bool{}
		add := func(ty types.Type) {
			if it, ok := ty.Underlying().(*types.Interface); ok {
				for i := 0; i < it.NumMethods(); i++ {
					t.ifaceNames[it.Method(i).Name()] = true
				}
			}
		}
		for _, tv := range t.info.Types {
			if tv.IsType() && tv.Type != nil {
				add(tv.Type)
			}
		}
		seen := map[*types.Package]bool{}
		var scan func(p *types.Package)
		scan = func(p *types.Package) {
			if seen[p] {
				return
			}
			seen[p] = true
			if p != t.pkg && !t.isDep(p) {
				return
			}
			for _, n := range p.Scope().Names() {
				if tn, ok := p.Scope().Lookup(n).(*types.TypeName); ok {
					add(tn.Type())
				}
			}
			for _, q := range p.Imports() {
				scan(q)
			}
		}
		scan(t.pkg)
	}
	return t.ifaceNames[name]
}
