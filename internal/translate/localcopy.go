package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// localCopies are the local variables of a body that are struct or array
// values with a slice, a map or a pointer in them (issue #98). In the model
// such a value is a copy with one owner. In Go a copy shares the memory of
// its slices, maps and pointers with the value it was copied from. So a
// write through a slice, a map or a pointer of a local (t.items[0] = 1,
// t.m[k] = v, *t.p = 1, t.buf.WriteString(s)) is an error if:
//
//   - the local can be a copy of another value: t := *p, t := ss[i], b := a,
//     the value of a range, the result of a call. A local is new only if
//     each of its values is the zero value or a composite literal whose
//     slices, maps and pointers are new (make, a literal, nil, &T{…}, the
//     result of a call) or are copies that checkAliasing rejects; or
//   - a copy of the local is made before the write: ss = append(ss, t),
//     b := t, f(t). The copy sees the write in Go.
//
// The check follows the locals that the body declares, and not those of the
// function literals in it: checkParamWrites checks each literal by itself.
// It sees the writes in the literals too.
type localCopies struct {
	f      *funcCtx
	body   *ast.BlockStmt
	params map[*types.Var]bool
	vars   map[*types.Var]bool      // the locals that the check follows
	srcs   map[*types.Var][]copySrc // the values that each local takes
	outs   map[*types.Var][]copyOut // the copies of each local
	loops  []ast.Node
	memo   map[*types.Var]string
	busy   map[*types.Var]bool
}

// copySrc is a value that a local takes at the statement at: an expression,
// or else the zero value (zero), a value of a range over e (rng), or one
// value of the tuple e (tuple).
type copySrc struct {
	e     ast.Expr
	at    ast.Node
	zero  bool
	rng   bool
	tuple bool
	res   int // the value of the tuple
}

// copyOut is a copy of a local at the statement at, with the rule that
// would accept a write through the local after it.
type copyOut struct {
	at   ast.Node
	rule string
}

// copyType: a struct or an array value that can share memory with its
// copies.
func copyType(ty types.Type) bool {
	switch ty.Underlying().(type) {
	case *types.Struct, *types.Array:
		return mayShare(ty)
	}
	return false
}

func (f *funcCtx) localCopies(body *ast.BlockStmt, params map[*types.Var]bool) *localCopies {
	t := f.t
	lc := &localCopies{
		f:      f,
		body:   body,
		params: params,
		vars:   map[*types.Var]bool{},
		srcs:   map[*types.Var][]copySrc{},
		outs:   map[*types.Var][]copyOut{},
		memo:   map[*types.Var]string{},
		busy:   map[*types.Var]bool{},
	}
	if body == nil {
		return lc
	}
	add := func(id *ast.Ident, lits int) *types.Var {
		if id == nil || id.Name == "_" {
			return nil
		}
		if v, ok := t.info.Defs[id].(*types.Var); ok {
			if lits == 0 && copyType(v.Type()) {
				lc.vars[v] = true
			}
			return v
		}
		v, _ := t.info.Uses[id].(*types.Var)
		return v
	}
	// The named results of the function start as zero values.
	if f.fd != nil && body == f.fd.Body && f.fd.Type.Results != nil {
		for _, fl := range f.fd.Type.Results.List {
			for _, id := range fl.Names {
				if v := add(id, 0); v != nil {
					lc.srcs[v] = append(lc.srcs[v], copySrc{zero: true})
				}
			}
		}
	}
	lits := 0
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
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
		case *ast.ForStmt:
			lc.loops = append(lc.loops, n)
		case *ast.RangeStmt:
			lc.loops = append(lc.loops, n)
			for _, e := range []ast.Expr{n.Key, n.Value} {
				id, _ := e.(*ast.Ident)
				if v := add(id, lits); v != nil {
					lc.srcs[v] = append(lc.srcs[v], copySrc{e: n.X, at: n, rng: true})
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				v := add(id, lits)
				if v == nil {
					continue
				}
				switch {
				case len(n.Values) == 0:
					lc.srcs[v] = append(lc.srcs[v], copySrc{zero: true})
				case len(n.Values) == len(n.Names):
					lc.srcs[v] = append(lc.srcs[v], copySrc{e: n.Values[i], at: n})
				default:
					lc.srcs[v] = append(lc.srcs[v], copySrc{e: n.Values[0], at: n, tuple: true, res: i})
				}
			}
		case *ast.AssignStmt:
			if n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
				break
			}
			for i, l := range n.Lhs {
				id, _ := ast.Unparen(l).(*ast.Ident)
				v := add(id, lits)
				if v == nil {
					continue
				}
				if len(n.Lhs) == len(n.Rhs) {
					lc.srcs[v] = append(lc.srcs[v], copySrc{e: n.Rhs[i], at: n})
				} else if len(n.Rhs) == 1 {
					lc.srcs[v] = append(lc.srcs[v], copySrc{e: n.Rhs[0], at: n, tuple: true, res: i})
				}
			}
		case *ast.TypeSwitchStmt:
			// switch v := x.(type): v is a copy of the dynamic value.
			for _, c := range n.Body.List {
				if v, ok := t.info.Implicits[c].(*types.Var); ok && lits == 0 && copyType(v.Type()) {
					lc.vars[v] = true
					lc.srcs[v] = append(lc.srcs[v], copySrc{at: n, tuple: true})
				}
			}
		}
		return true
	})
	lc.findCopies()
	return lc
}

// declared tells whether the body declares v.
func (lc *localCopies) declared(v *types.Var) bool {
	return v.Pos() >= lc.body.Pos() && v.Pos() < lc.body.End()
}

// live tells whether v can be read after the statement at (liveAfter).
func (lc *localCopies) live(v *types.Var, at ast.Node) bool {
	return lc.f.liveAfter(v, at)
}

// rule gives "" if the local v is new on each path, else the rule that
// would accept a write through it.
func (lc *localCopies) rule(v *types.Var) string {
	if r, ok := lc.memo[v]; ok {
		return r
	}
	if lc.busy[v] {
		return ""
	}
	lc.busy[v] = true
	r := ""
	for _, s := range lc.srcs[v] {
		if r = lc.ruleOfSrc(s); r != "" {
			break
		}
	}
	delete(lc.busy, v)
	lc.memo[v] = r
	return r
}

func (lc *localCopies) ruleOfSrc(s copySrc) string {
	switch {
	case s.zero:
		return ""
	case s.rng:
		// for _, s := range ss: s is a copy of an element of ss.
		return lc.ruleOfPlace(s.e, s.at)
	case s.tuple:
		if s.e == nil {
			return RuleHeap
		}
		if c, ok := ast.Unparen(s.e).(*ast.CallExpr); ok {
			// t, err := f(): the result of a call is new unless it can
			// share the memory of an argument (issue #88).
			if lc.f.t.resultSharesN(c, s.res) {
				return RuleSummary
			}
			return ""
		}
		// t, ok := m[k], t, ok := x.(T), t, ok := <-ch.
		return lc.ruleOfPlace(s.e, s.at)
	}
	return lc.ruleOfValue(s.e, s.at)
}

// ruleOfValue gives "" if e makes a new struct or array value, else the
// rule that would accept a write through a copy of it.
func (lc *localCopies) ruleOfValue(e ast.Expr, at ast.Node) string {
	t := lc.f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			if r := lc.ruleOfElem(el, at); r != "" {
				return r
			}
		}
		return ""
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			return lc.ruleOfValue(x.Args[0], at) // a conversion
		}
		// The result can share memory with the arguments: a fact about
		// the function (issue #88).
		if t.resultShares(x) {
			return RuleSummary
		}
		return ""
	case *ast.Ident:
		if isNil(t.info, x) {
			return ""
		}
	}
	return lc.ruleOfPlace(e, at)
}

// ruleOfElem gives "" if the element el of a composite literal is new or
// is checked elsewhere.
func (lc *localCopies) ruleOfElem(el ast.Expr, at ast.Node) string {
	t := lc.f.t
	ty := t.typeOf(el)
	if ty == nil || !mayShare(ty) {
		return ""
	}
	switch ty.Underlying().(type) {
	case *types.Interface:
		// No write goes through an interface value.
		return ""
	case *types.Struct, *types.Array:
		return lc.ruleOfValue(el, at)
	}
	// A slice, a map or a pointer.
	switch x := ast.Unparen(el).(type) {
	case *ast.CallExpr:
		// The result of a call is new, unless it can share the memory of
		// an argument (issue #104).
		if t.resultShares(x) {
			return RuleSummary
		}
		return ""
	case *ast.Ident:
		if isNil(t.info, x) {
			return ""
		}
		v, _ := t.info.Uses[x].(*types.Var)
		if _, ptr := ty.Underlying().(*types.Pointer); v == nil || ptr {
			// checkAliasing rejects a copy of a pointer in a function
			// that writes through a pointer.
			return ""
		}
		// A slice or a map variable (issue #87): checkAliasing accepts a
		// move or a copy that is not written. The literal is new only if
		// v is a local that is not used after it and holds new memory.
		return lc.ruleOfRef(v, at)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			if cl, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
				return lc.ruleOfValue(cl, at)
			}
			return "" // &x: an error of its own
		}
	}
	if newSlice(t, el) {
		return ""
	}
	return lc.ruleOfPlace(el, at)
}

// ruleOfRef gives "" if a copy of the slice or map variable v at the
// statement at is a move of new memory: v is a local of the body that is
// not used after at, and each value that it takes is new (refValues).
func (lc *localCopies) ruleOfRef(v *types.Var, at ast.Node) string {
	f := lc.f
	switch {
	case isGlobalVar(v), lc.params[v], f.isParamVar(v), !lc.declared(v):
		return RuleHeap // the caller or the rest of the program has it
	case lc.live(v, at):
		return RuleHeap // two names
	}
	return lc.refValues(v)
}

// refValues gives "" if each value of the slice or map local v is new
// memory: the zero value, a literal, make, the result of a call that shares
// no argument, a move of another such local, and v itself after append or a
// slice expression (v = append(v, x), v = v[1:]).
func (lc *localCopies) refValues(v *types.Var) string {
	if r, ok := lc.memo[v]; ok {
		return r
	}
	if lc.busy[v] {
		return ""
	}
	lc.busy[v] = true
	r := ""
	for _, s := range lc.srcs[v] {
		if s.zero {
			continue
		}
		if s.rng || s.tuple || s.e == nil {
			r = RuleHeap
			if c, ok := ast.Unparen(s.e).(*ast.CallExpr); ok && s.tuple && !lc.f.t.resultShares(c) {
				r = "" // b, err := f(): new memory
			}
			if r != "" {
				break
			}
			continue
		}
		e := ast.Unparen(s.e)
		for {
			if se, ok := e.(*ast.SliceExpr); ok {
				e = ast.Unparen(se.X)
				continue
			}
			if c, ok := e.(*ast.CallExpr); ok && lc.f.t.isBuiltinAppend(c) && len(c.Args) > 0 {
				e = ast.Unparen(c.Args[0])
				continue
			}
			break
		}
		if id, ok := e.(*ast.Ident); ok && lc.f.t.info.Uses[id] == v {
			continue // v = append(v, x), v = v[1:]
		}
		if r = lc.ruleOfElem(e, s.at); r != "" {
			break
		}
	}
	delete(lc.busy, v)
	lc.memo[v] = r
	return r
}

// ruleOfPlace is the rule for a copy of the place e (or of a part of it) at
// the statement at.
func (lc *localCopies) ruleOfPlace(e ast.Expr, at ast.Node) string {
	f := lc.f
	r := f.rootVar(e)
	switch {
	case r == nil:
		if hasCall(f.t.info, e) {
			return RuleSummary
		}
		return RuleHeap
	case isGlobalVar(r), lc.params[r], f.isParamVar(r), !lc.declared(r):
		// The caller or the rest of the program has the memory.
		return RuleHeap
	case lc.vars[r]:
		if rr := lc.rule(r); rr != "" {
			return rr
		}
	}
	if !lc.live(r, at) {
		return RuleMove // the first name is not used after the copy
	}
	return RuleHeap
}

// findCopies finds the copies of each local: a place of the local (the
// local, a field, an element of an array) that is a struct or an array
// value and goes into another variable, a literal, a call or a channel.
func (lc *localCopies) findCopies() {
	t := lc.f.t
	var stack []ast.Node
	ast.Inspect(lc.body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || !lc.vars[v] {
			return true
		}
		// The largest place of the local around the use.
		var e ast.Expr = id
		i := len(stack) - 2
		for ; i >= 0; i-- {
			switch p := stack[i].(type) {
			case *ast.ParenExpr:
				e = p
				continue
			case *ast.SelectorExpr:
				if s, ok := t.info.Selections[p]; ok && s.Kind() == types.FieldVal && p.X == e && !t.isPointer(p.X) {
					e = p
					continue
				}
			case *ast.IndexExpr:
				if _, ok := t.typeOf(p.X).Underlying().(*types.Array); ok && p.X == e {
					e = p
					continue
				}
			}
			break
		}
		if i < 0 {
			return true
		}
		// types.Info.Types has no entry for an identifier that is assigned
		// to or declared; its type is the type of the variable.
		ety := t.typeOf(e)
		if ety == nil && e == ast.Expr(id) {
			ety = t.substType(v.Type())
		}
		if !copyType(ety) {
			return true
		}
		rule := ""
		switch p := stack[i].(type) {
		case *ast.AssignStmt:
			for k, r := range p.Rhs {
				if r == e && !(len(p.Lhs) == len(p.Rhs) && isBlank(p.Lhs[k])) {
					rule = RuleHeap
				}
			}
		case *ast.ValueSpec, *ast.CompositeLit, *ast.KeyValueExpr, *ast.SendStmt:
			if kv, ok := p.(*ast.KeyValueExpr); ok && kv.Key == e {
				break
			}
			if s, ok := p.(*ast.SendStmt); ok && s.Chan == e {
				break
			}
			rule = RuleHeap
		case *ast.CallExpr:
			if p.Fun == e {
				break
			}
			if fid, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[fid].(*types.Builtin); ok {
					if b.Name() == "append" {
						rule = RuleHeap
					}
					break
				}
			}
			if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() {
				rule = RuleHeap // a conversion: a copy
				break
			}
			if t.callKeeps(p, e) {
				rule = RuleSummary // the callee can keep the copy
			}
		case *ast.SelectorExpr:
			// A method with a value receiver gets a copy.
			if s, ok := t.info.Selections[p]; ok && s.Kind() == types.MethodVal {
				if sig, ok := s.Obj().Type().(*types.Signature); ok && sig.Recv() != nil {
					if _, ptr := sig.Recv().Type().Underlying().(*types.Pointer); !ptr && !types.IsInterface(sig.Recv().Type()) {
						// Unless the method does not keep it (issue #88).
						var call *ast.CallExpr
						if i > 0 {
							call, _ = stack[i-1].(*ast.CallExpr)
						}
						if call == nil || ast.Unparen(call.Fun) != p || t.callKeeps(call, e) {
							rule = RuleSummary
						}
					}
				}
			}
		}
		if rule != "" {
			lc.outs[v] = append(lc.outs[v], copyOut{at: lc.stmtIn(stack[:i+1]), rule: rule})
		}
		return true
	})
}

// stmtIn gives the innermost statement of the stack.
func (lc *localCopies) stmtIn(stack []ast.Node) ast.Node {
	for i := len(stack) - 1; i >= 0; i-- {
		switch stack[i].(type) {
		case ast.Stmt, *ast.ValueSpec:
			return stack[i]
		}
	}
	return stack[0]
}

func isBlank(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == "_"
}

// after tells whether w can run after the copy at of v (runsAfter).
func (lc *localCopies) after(v *types.Var, at, w ast.Node) bool {
	return lc.f.runsAfter(v, at, w)
}

// write checks a write through the local v at the place l. buf: a write
// to a bytes.Buffer or a strings.Builder value.
func (lc *localCopies) write(l ast.Expr, v *types.Var, buf bool) {
	if !lc.vars[v] {
		return
	}
	t := lc.f.t
	what := "a write through a slice, a map or a pointer"
	if buf {
		what = "a write to a bytes.Buffer or a strings.Builder value"
	}
	if r := lc.rule(v); r != "" {
		t.unsupportedShared(l, what+" in a copy of a struct or an array value: in Go the value that it was copied from sees the write, and the model writes only the copy (use a pointer)", r)
		return
	}
	for _, o := range lc.outs[v] {
		if lc.after(v, o.at, l) {
			t.unsupportedShared(l, what+" in a struct or an array value after a copy of it: in Go the copy sees the write, and the model does not (use a pointer)", o.rule)
			return
		}
	}
}

// callWrite checks an argument a that the call writes (issue #85): a place
// of a local copy, such as fill(t.items), set(&t.inner) or it.Next(). It is
// a write through the copy if the callee can write past the memory of the
// copy itself (deepWrites).
func (lc *localCopies) callWrite(call *ast.CallExpr, a ast.Expr) {
	f := lc.f
	v := f.rootVar(a)
	if v == nil || !lc.vars[v] {
		return
	}
	if f.t.argLevel(call, a) < 1 {
		return // set(&t.n), it.Next(): a write to the copy only
	}
	lc.write(a, v, false)
}

// deepWrites tells whether the function fn can write the memory that the
// slices, maps and pointers of its parameter i (the receiver is 0) point
// to, past the parameter's own memory: for a pointer parameter p, a write
// such as p.list.size = 0 or p.items[0] = 1, and not p.index++. An append
// writes only past the length of its slice, so it counts only if the function
// can also cut a slice of the parameter (growth). A call of a
// pointer method on a local copy (it.Next()) is safe if the method writes
// only the fields of the copy. For another package of the program, the
// check analyses that package (depInOut). For a function of the standard
// library, or whose writes the check cannot follow, it is true.
func (t *translator) deepWrites(fn *types.Func, i int) bool {
	if fn == nil {
		return true
	}
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		out, ok := t.opts.depDeep[fn.Pkg().Path()][funcKey(fn)]
		return !ok || out[i]
	}
	if t.deepOut == nil {
		t.findDeepOut()
	}
	out, ok := t.deepOut[fn.Origin()]
	return !ok || out[i]
}

// funcKey names a function or a method in its package: T.M for a method.
// It does not use the path of the package, which is not the same when the
// package is checked by itself (depInOut).
func funcKey(fn *types.Func) string {
	if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
		ty := sig.Recv().Type()
		if p, ok := ty.(*types.Pointer); ok {
			ty = p.Elem()
		}
		if n, ok := types.Unalias(ty).(*types.Named); ok {
			return n.Obj().Name() + "." + fn.Name()
		}
	}
	return fn.Name()
}

// findDeepOut computes deepOut for the functions of the package: the least
// set of parameters that a write reaches, to a fixed point over the calls.
func (t *translator) findDeepOut() {
	t.deepOut = map[*types.Func]map[int]bool{}
	var fds []*ast.FuncDecl
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					fds = append(fds, fd)
					t.deepOut[fn] = map[int]bool{}
					if docHas(fd.Doc, "//lean:trusted") {
						for i, use := range t.paramUses[fn] {
							if use&usedWrite != 0 {
								t.deepOut[fn][i] = true
							}
						}
					}
				}
			}
		}
	}
	if t.growth == nil {
		t.findGrowth()
	}
	for fn, out := range t.deepOut {
		g := t.growth[fn]
		for k := range allParams(fn.Type().(*types.Signature)) {
			if growthHas(g.appends, k) && growthHas(g.shrinks, k) {
				out[k] = true
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			fn := t.info.Defs[fd.Name].(*types.Func)
			out := t.deepOut[fn]
			index := map[types.Object]int{}
			for k, p := range allParams(fn.Type().(*types.Signature)) {
				index[p] = k
			}
			fresh := t.freshLocals(fd.Body)
			// mark records a write at the given level of the place e:
			// level 1 is the memory that a pointer parameter points to.
			mark := func(e ast.Expr, level int) {
				id, _ := t.placeRoot(e)
				if id == nil {
					changed = changed || !out[-1]
					out[-1] = true // a write the check cannot follow
					return
				}
				o := t.info.Uses[id]
				if o == nil {
					o = t.info.Defs[id]
				}
				if k, ok := index[o]; ok {
					_, ptr := o.Type().Underlying().(*types.Pointer)
					if (level >= 2 || !ptr && level >= 1) && !out[k] {
						out[k] = true
						changed = true
					}
					return
				}
				if v, ok := o.(*types.Var); ok && fresh[v] {
					return // new memory of the function
				}
				if !out[-1] {
					out[-1] = true
					changed = true
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					for _, l := range n.Lhs {
						if t.sharedRoot(l) != nil {
							mark(l, t.levels(l))
						}
					}
				case *ast.IncDecStmt:
					if t.sharedRoot(n.X) != nil {
						mark(n.X, t.levels(n.X))
					}
				case *ast.CallExpr:
					if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
						if b, ok := t.info.Uses[id].(*types.Builtin); ok {
							switch b.Name() {
							case "delete", "clear", "copy":
								mark(n.Args[0], t.levels(n.Args[0])+1)
							}
						}
					}
					if op := t.stateWrite(n); op != nil {
						// The bytes of a buffer are memory past the buffer.
						if op.typ != "Reader" {
							mark(op.recv, t.levels(op.recv)+2)
						}
						// The p of r.Read(p) and b.Read(p): its elements (issue #141).
						for _, a := range op.slices() {
							mark(a, t.levels(a)+1)
						}
						return true
					}
					for _, a := range t.inoutArgs(n) {
						level := t.argLevel(n, a)
						mark(a, level)
					}
				}
				return true
			})
		}
	}
	// A function with a write that the check cannot follow writes each
	// parameter.
	for fn, out := range t.deepOut {
		if out[-1] {
			for k := range allParams(fn.Type().(*types.Signature)) {
				out[k] = true
			}
		}
	}
}

// deepLevels is more levels than a type has: a write of a callee that goes
// past the first level can go to each one behind the argument.
const deepLevels = 1 << 20

// argLevel gives the level (see levels) of the deepest write of the call
// through its in-out argument a: the steps of a, one for the write of the
// callee, all of them if the callee writes deep, and one less for &x or for a
// pointer method on a value.
func (t *translator) argLevel(call *ast.CallExpr, a ast.Expr) int {
	callee := t.calledFunc(call)
	var all []ast.Expr
	if callee != nil {
		all = call.Args
		if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
			all = append([]ast.Expr{sel.X}, all...)
		}
	}
	j := -1
	for k, x := range all {
		if t.inoutArg(x) == a {
			j = k
		}
	}
	level := t.levels(a) + 1
	if j < 0 || t.deepWrites(callee, j) {
		level += deepLevels // not known how deep: g.rows[i][j] = v is three
	}
	if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND {
		level-- // &x: the callee writes x
	} else if ty := t.typeOf(a); ty != nil && !isRefType(ty) {
		level-- // x.M() with a pointer receiver: &x
	}
	return level
}

// levels gives the number of steps through a pointer, a slice or a map in
// the place e: 1 for p.n with p a pointer, 2 for p.items[0].
func (t *translator) levels(e ast.Expr) int {
	n := 0
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if t.isPointer(x.X) {
				n++
			}
			e = x.X
		case *ast.IndexExpr:
			if t.isSliceOrMap(x.X) || t.isPointer(x.X) {
				n++
			}
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			n++
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return n
			}
			e = x.X
		default:
			return n
		}
	}
}

// freshLocals gives the local variables of a body whose values are all new:
// the zero value, a composite literal, &T{…}, new, make, nil or the result
// of a call. A write through one of them does not reach a parameter.
func (t *translator) freshLocals(body *ast.BlockStmt) map[*types.Var]bool {
	fresh := map[*types.Var]bool{}
	bad := map[*types.Var]bool{}
	isNew := func(e ast.Expr) bool {
		switch x := ast.Unparen(e).(type) {
		case *ast.CompositeLit:
			return true
		case *ast.CallExpr:
			// A result that is a place of an argument is not new
			// (issue #88).
			return !t.resultShares(x)
		case *ast.UnaryExpr:
			_, ok := ast.Unparen(x.X).(*ast.CompositeLit)
			return ok && x.Op == token.AND
		case *ast.Ident:
			return isNil(t.info, x)
		}
		return false
	}
	set := func(id *ast.Ident, e ast.Expr, ok bool) {
		o := t.info.Defs[id]
		if o == nil {
			o = t.info.Uses[id]
		}
		v, isVar := o.(*types.Var)
		if !isVar || v.Pos() < body.Pos() || v.Pos() >= body.End() {
			return
		}
		if ok && (e == nil || isNew(e)) {
			fresh[v] = true
		} else {
			bad[v] = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ValueSpec:
			for k, id := range n.Names {
				switch {
				case len(n.Values) == 0:
					set(id, nil, true)
				case len(n.Values) == len(n.Names):
					set(id, n.Values[k], true)
				default:
					set(id, n.Values[0], false)
				}
			}
		case *ast.AssignStmt:
			for k, l := range n.Lhs {
				id, ok := ast.Unparen(l).(*ast.Ident)
				if !ok {
					continue
				}
				if len(n.Lhs) == len(n.Rhs) {
					set(id, n.Rhs[k], true)
				} else if c, isCall := ast.Unparen(n.Rhs[0]).(*ast.CallExpr); isCall {
					set(id, c, true)
				} else {
					set(id, nil, false)
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, ok := e.(*ast.Ident); ok {
					set(id, nil, false)
				}
			}
		}
		return true
	})
	for v := range bad {
		delete(fresh, v)
	}
	return fresh
}
