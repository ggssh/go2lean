package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// sharedCopies checks the copies of a body that share memory with the place
// they were copied from (issue #100): a local slice or map, or a local
// struct or array value with a slice, a map or a pointer in it, that takes
// the value of a place. The place can be a variable, a field (x := t.items),
// an element (r := rows[i], t := ss[i]), *p (t := *p), the value of a
// range, a field of a composite literal (s := S{items: t.items}), or an
// argument of a call whose result can share memory with it (x := t.Items()).
// In the model the copy is a value with one owner. In Go the copy and the
// place share the memory past the value: the elements of a slice, the
// entries of a map, the memory that a pointer points to. So the model and
// Go differ:
//
//   - after a write through the place to that memory, if the copy is read
//     after the write (x := t.items; t.items[0] = 1; return x[0]); and
//   - after a write through a copy of a slice or a map to its elements, if
//     the place is read after the write or its memory lives on (x :=
//     t.items; x[0] = 1, with t a parameter). For a struct or an array
//     copy, localCopies checks this direction (issue #98).
//
// A copy of a slice or map variable (b := a) is an error of its own
// (checkAliasing), and so is a copy of a pointer in a function that writes
// through a pointer; this check does not follow them. Two places share
// memory here only if they have the same root variable and no two fields on
// their paths differ.
type sharedCopies struct {
	lc     *localCopies
	vars   map[*types.Var]bool       // the locals that the check follows
	order  []*types.Var              // the same, in the order of the text
	kills  map[*types.Var][]ast.Node // the statements that give a local a new value
	sets   map[string][]ast.Node     // the assignments to each place, by its text
	copies map[*types.Var][]copyFrom // the places each local is a copy of
	memo   map[*types.Var][]copyFrom // the origins of each local, by chains
	busy   map[*types.Var]bool
	fresh  map[*types.Var]bool // freshLocals of the body, when needed
	// rejected: the positions with an error already, from checkAliasing:
	// a copy there is not followed, so that it gives one error.
	rejected map[token.Position]bool
	nbusy    map[*types.Var]bool // newLocal is on the variable
}

// copyFrom is a place that a local is a copy of, at the statement at (a
// range statement for the value of a range).
type copyFrom struct {
	at    ast.Node
	root  *types.Var
	path  []string // the fields of the place (".f"), and "[]" for an element
	level int      // the steps of the place through a pointer, a slice or a map
	call  bool     // the place is an argument of a call that gives the copy
	// longer: the copy is the result of append on the place (b :=
	// append(a, v)), so it can be longer than the place and see a write
	// past the length of the place.
	longer bool
	src    ast.Expr // the place
}

// writeAt is a write to the place e at the statement at, to its memory at
// the given level (see levels). elem: a write to an element of a slice or
// a map, or by a call, and not to a field or a variable.
type writeAt struct {
	n     ast.Node // where the error goes
	e     ast.Expr
	at    ast.Node
	level int
	elem  bool
	// appends: the write is append(e, …): it writes the memory past the
	// length of e, which only a longer slice of that memory sees. An append
	// to x[:i] writes the elements of x from i too (truncated), so it is
	// not one of these.
	appends bool
	// grows: the write is append(e, …) or a call of an append function
	// (slices.Insert, slices.Delete), which can also move the elements.
	grows bool
	// call: the write is an append in a function that the statement calls
	// (issue #980). checkPairs knows which names of the memory can be longer.
	call bool
}

// shareType: a type whose copies share memory past the value, and that this
// check follows: a slice, a map, or a struct or an array value with a
// slice, a map or a pointer in it.
func shareType(ty types.Type) bool {
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return copyType(ty)
}

func (f *funcCtx) checkSharedCopies(lc *localCopies) {
	t := f.t
	body := lc.body
	if body == nil {
		return
	}
	sc := &sharedCopies{
		lc:       lc,
		vars:     map[*types.Var]bool{},
		kills:    map[*types.Var][]ast.Node{},
		sets:     map[string][]ast.Node{},
		copies:   map[*types.Var][]copyFrom{},
		memo:     map[*types.Var][]copyFrom{},
		busy:     map[*types.Var]bool{},
		rejected: map[token.Position]bool{},
		nbusy:    map[*types.Var]bool{},
	}
	for _, e := range t.errs {
		sc.rejected[e.Pos] = true
	}
	var writes []writeAt
	addWrite := func(n ast.Node, e ast.Expr, at ast.Node, level int, elem bool) {
		if f.rootVar(e) != nil {
			writes = append(writes, writeAt{n: n, e: e, at: at, level: level, elem: elem})
		}
	}
	isElem := func(e ast.Expr) bool {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		return ok && t.isSliceOrMap(ix.X)
	}
	defVar := func(id *ast.Ident, lits int) *types.Var {
		if id == nil || id.Name == "_" {
			return nil
		}
		v, ok := t.info.Defs[id].(*types.Var)
		if !ok {
			v, _ = t.info.Uses[id].(*types.Var)
		}
		if v == nil || lits > 0 || !lc.declared(v) || !shareType(v.Type()) {
			return nil
		}
		return v
	}
	lits := 0
	var stack []ast.Node
	stmt := func() ast.Node { return lc.stmtIn(stack) }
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
		case *ast.RangeStmt:
			if id, ok := n.Value.(*ast.Ident); ok && lits == 0 {
				if v := defVar(id, lits); v != nil {
					sc.addRange(v, n)
				}
			}
		case *ast.ValueSpec:
			if lits == 0 {
				for i, id := range n.Names {
					if v := defVar(id, lits); v != nil {
						switch {
						case len(n.Values) == len(n.Names):
							sc.add(v, n.Values[i], n, 0)
						case len(n.Values) == 1:
							sc.add(v, n.Values[0], n, i)
						}
					}
				}
			}
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				addWrite(l, l, n, t.levels(l), isElem(l))
				// Only a new value counts: t.items = append(t.items, v)
				// and t.items = t.items[1:] keep the memory (issue #87).
				if k := placeKey(l); k != "" && n.Tok == token.ASSIGN && len(n.Lhs) == len(n.Rhs) && newValue(t, n.Rhs[i]) {
					sc.sets[k] = append(sc.sets[k], n)
				}
				if lits > 0 || n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
					continue
				}
				id, _ := ast.Unparen(l).(*ast.Ident)
				if v := defVar(id, lits); v != nil {
					switch {
					case len(n.Lhs) == len(n.Rhs):
						sc.add(v, n.Rhs[i], n, 0)
					case len(n.Rhs) == 1:
						sc.add(v, n.Rhs[0], n, i)
					}
				}
			}
		case *ast.IncDecStmt:
			addWrite(n.X, n.X, n, t.levels(n.X), isElem(n.X))
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "delete", "clear", "copy":
						addWrite(n.Args[0], n.Args[0], stmt(), t.levels(n.Args[0])+1, true)
					}
				}
			}
			if op := t.stateWrite(n); op != nil {
				// The bytes of a buffer are memory past the buffer.
				if op.recv != nil && op.typ != "Reader" {
					addWrite(op.recv, op.recv, stmt(), t.levels(op.recv)+2, true)
				}
				// The p of r.Read(p) and b.Read(p): its elements (issue #141).
				for _, a := range op.slices() {
					addWrite(a, a, stmt(), t.levels(a)+1, true)
				}
				return true
			}
			for _, a := range t.inoutArgs(n) {
				addWrite(a, a, stmt(), t.argLevel(n, a), true)
			}
			for _, a := range t.callGrowth(n) {
				if e := t.inoutArg(a.e); a.appends {
					writes = append(writes, writeAt{n: e, e: e, at: stmt(), level: t.levels(e) + deepLevels, elem: true, appends: !a.shrinks, grows: true, call: true})
				}
			}
			// append(a, …) writes the memory of a past its length, which
			// a longer slice of the same memory can see (issue #87).
			if t.isBuiltinAppend(n) && len(n.Args) > 0 && !newSlice(t, n.Args[0]) && f.rootVar(n.Args[0]) != nil {
				writes = append(writes, writeAt{n: n, e: n.Args[0], at: stmt(), level: t.levels(n.Args[0]) + 1, elem: true, appends: !truncated(t, n.Args[0]), grows: true})
			}
			// An append function writes the memory of its slice argument
			// past its length, as append does (issue #121). slices.Insert
			// and slices.Delete also move the elements in its length.
			if a, std := t.appendArg(n); a != nil && !newSlice(t, a) && f.rootVar(a) != nil {
				writes = append(writes, writeAt{n: n, e: a, at: stmt(), level: t.levels(a) + 1, elem: true, appends: !std && !truncated(t, a), grows: true})
			}
		}
		return true
	})
	// An error at a write that another check rejects already is not
	// repeated.
	seen := map[token.Position]bool{}
	for _, e := range t.errs {
		seen[e.Pos] = true
	}
	for _, w := range writes {
		pos := t.fset.Position(w.n.Pos())
		if seen[pos] {
			continue
		}
		if rule, through := sc.check(w); rule != "" {
			seen[pos] = true
			if through {
				t.unsupportedShared(w.n, "a write through a copy of a slice or a map: in Go the place that it was copied from sees the write, and the model writes only the copy (use one name)", rule)
			} else {
				t.unsupportedShared(w.n, "a write to memory that a copy made before shares: in Go the copy sees the write, and the model writes only the place (use one name, or a pointer)", rule)
			}
		}
	}
	// The body of each range loop (issues #68 and #131).
	sc.checkRanges(writes, seen)
	// Stores of values that share memory with a place (issue #104).
	sc.checkStores(writes, seen)
	// Two names for memory that comes from a third place (issue #913).
	f.checkPairs(lc, writes, seen)
}

// checkStores checks the stores of a body (issue #104): a slice, a map, a
// pointer, or a struct or an array value with one in it, that goes into a
// place that the checks of locals do not follow: a field, an element, a map
// entry, a parameter, a variable of the package, an argument of append, an
// element of a literal stored in one of these, or a channel. If the value
// can share memory with another place that lives on (a parameter, a field,
// an element, *p, a variable of the package, a local that is read later, or
// the result of a call that can share an argument), Go has two names for
// the memory and the model has two copies of it. So a store is an error in
// a function that writes memory behind a slice, a map or a pointer, and a
// store into a variable of the package or a channel is an error in any
// function: the rest of the program can write the memory. A new value (a
// literal, make, nil, the result of a call that gives new memory, a new
// local that is not read after the store) is not an error.
//
// A store into a local is not checked here: localCopies and sharedCopies
// follow the locals. A function with no write can store a value into a
// local and return it: findResShares follows the stores into the fields
// and the elements of a local, and the arguments of append, so the caller
// knows that the result shares memory with the arguments.
func (sc *sharedCopies) checkStores(writes []writeAt, seen map[token.Position]bool) {
	f := sc.lc.f
	t := f.t
	own := f.appendParam()
	wrote := false
	for _, w := range writes {
		// An append writes only past the length of its slice: the
		// assignment of its result is the write that counts here.
		if w.level >= 1 && !w.appends {
			wrote = true
			break
		}
	}
	// store checks the value e (its result res, for a call with more than
	// one) that goes to dst (nil for an argument of append or a send) at
	// the statement at. always: the store is an error in any function.
	var store func(e ast.Expr, res int, at ast.Node, dst, outer ast.Expr, always bool)
	store = func(e ast.Expr, res int, at ast.Node, dst, outer ast.Expr, always bool) {
		e = ast.Unparen(e)
		if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if cl, ok := ast.Unparen(u.X).(*ast.CompositeLit); ok {
				e = cl
			}
		}
		if cl, ok := e.(*ast.CompositeLit); ok {
			// Each element of a literal is stored with it.
			for _, el := range cl.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					el = kv.Value
				}
				if outer == nil {
					outer = dst
				}
				store(el, 0, at, nil, outer, always)
			}
			return
		}
		if !wrote && !always {
			return
		}
		ty := t.typeOf(e)
		if tup, ok := ty.(*types.Tuple); ok {
			if res >= tup.Len() {
				return
			}
			ty = tup.At(res).Type()
		}
		if ty == nil || types.IsInterface(ty) || !shareType(ty) && !isRefType(ty) {
			return
		}
		rule := sc.storeRule(e, res, at, dst, outer)
		pos := t.fset.Position(e.Pos())
		if rule == "" || seen[pos] {
			return
		}
		seen[pos] = true
		t.unsupportedShared(e, "a slice, a map or a pointer that shares memory with another place, stored in a field, an element, a map, an append, a variable of the package or a channel: in Go a write through one place is seen through the other, and the model has two copies (use one name, or store a new value)", rule)
	}
	// dest tells whether the target l of an assignment is a place that the
	// checks of locals do not follow, and whether it is a variable of the
	// package.
	dest := func(l ast.Expr) (bool, bool) {
		if isBlank(l) {
			return false, false
		}
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			v, _ := t.info.Uses[id].(*types.Var)
			if v == nil || sc.lc.declared(v) || f.isNamedResult(v) {
				// A new or a local variable, or a named result, which
				// the function returns: its callers know what it
				// shares (findResShares).
				return false, false
			}
			return true, isGlobalVar(v)
		}
		r := f.rootVar(l)
		return true, r != nil && isGlobalVar(r)
	}
	lits := 0
	var stack []ast.Node
	ast.Inspect(sc.lc.body, func(n ast.Node) bool {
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
			if lits > 0 || n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
				break
			}
			if t.permutes(n) {
				break // a[i], a[j] = a[j], a[i]
			}
			for i, l := range n.Lhs {
				ok, global := dest(l)
				if !ok {
					continue
				}
				switch {
				case len(n.Lhs) == len(n.Rhs):
					store(n.Rhs[i], 0, n, l, nil, global)
				case len(n.Rhs) == 1:
					store(n.Rhs[0], i, n, l, nil, global)
				}
			}
		case *ast.SendStmt:
			if lits == 0 {
				store(n.Value, 0, n, nil, nil, true)
			}
		case *ast.CallExpr:
			if lits > 0 || !t.isBuiltinAppend(n) {
				break
			}
			// Only the result of an append that is stored: the value of
			// an assignment or a declaration (not a range over it, or an
			// argument of a call).
			var dst ast.Expr
			switch p := stack[len(stack)-2].(type) {
			case *ast.AssignStmt:
				for i, r := range p.Rhs {
					if r == n && len(p.Lhs) == len(p.Rhs) {
						dst = p.Lhs[i]
					}
				}
			case *ast.ValueSpec:
				for i, r := range p.Values {
					if r == n && i < len(p.Names) {
						dst = p.Names[i]
					}
				}
			}
			if _, isRet := stack[len(stack)-2].(*ast.ReturnStmt); isRet && own != nil {
				// return append(p, …) in an append function for p: the
				// result is stored in the caller's variable.
				dst = n.Args[0]
			}
			if dst == nil {
				break
			}
			at := sc.lc.stmtIn(stack)
			for i, a := range n.Args {
				if i == 0 {
					continue
				}
				if i == len(n.Args)-1 && n.Ellipsis.IsValid() {
					// append(a, b...) copies the elements of b (issue
					// #94): a store only if they can share memory. The
					// check takes b as the value that is stored.
					st, ok := t.typeOf(a).Underlying().(*types.Slice)
					if !ok || types.IsInterface(st.Elem()) || !mayHold(st.Elem()) {
						continue
					}
				}
				if own != nil && f.rootVar(n.Args[0]) == own && isIdent(n.Args[0]) && sc.selfStore(a, at, own) {
					// append(p, p[0]) in an append function for p: in Go
					// the result has two names for the memory of p[0], and
					// the caller cannot know it (issue #121).
					if pos := t.fset.Position(a.Pos()); !seen[pos] {
						seen[pos] = true
						t.unsupportedShared(a, "an append to the slice parameter of an append function of a value that shares memory with the slice: in Go the result has two names for that memory, and the model has two copies (append a new value)", RuleHeap)
					}
					continue
				}
				store(a, 0, at, nil, nil, false)
			}
		}
		return true
	})
}

// selfStore tells if the value e, appended to the slice parameter own of an
// append function, can share memory with own: e is not new memory, can
// hold a slice, a map or a pointer, and is not a place of another
// parameter (the summary of the function tells the callers that the result
// keeps it).
func (sc *sharedCopies) selfStore(e ast.Expr, at ast.Node, own *types.Var) bool {
	f := sc.lc.f
	t := f.t
	ty := t.typeOf(e)
	if ty == nil || types.IsInterface(ty) || !shareType(ty) && !isRefType(ty) {
		return false
	}
	if sc.storeRule(e, 0, at, nil, nil) == "" {
		return false
	}
	if r := f.rootVar(e); r != nil && r != own && (sc.lc.params[r] || f.isParamVar(r)) {
		return false
	}
	return true
}

// permutes tells whether the assignment a permutes places, as a swap
// a[i], a[j] = a[j], a[i] does: the places on the right are the places on
// the left. No memory gets a second name.
//
// It is false for the entries of a map that hold slices, maps or pointers:
// the pairs of names (checkPairs) stay at the old places (issue #963), so a
// store of an entry in another entry stays an error. It is also false for
// s[k()], s[k()] = s[k()], s[k()] if k changes the program: four elements.
func (t *translator) permutes(a *ast.AssignStmt) bool {
	if a.Tok != token.ASSIGN || len(a.Lhs) < 2 || len(a.Lhs) != len(a.Rhs) {
		return false
	}
	count := map[string]int{}
	for _, l := range a.Lhs {
		if t.inMapEntry(l) || t.twoValues(l) {
			return false
		}
		count[types.ExprString(l)]++
	}
	for _, r := range a.Rhs {
		k := types.ExprString(r)
		if count[k] == 0 {
			return false
		}
		count[k]--
	}
	return true
}

// newLocal tells whether the local v of the body holds new memory: its
// values are new (freshLocals, localCopies), and it is not a copy of a
// place (sharedCopies). It gives the rule for a copy of v otherwise.
func (sc *sharedCopies) newLocal(v *types.Var) (bool, string) {
	lc := sc.lc
	f := lc.f
	if sc.nbusy[v] {
		return false, RuleHeap
	}
	sc.nbusy[v] = true
	defer delete(sc.nbusy, v)
	for _, c := range sc.originsOf(v) {
		r := c.root
		// A move of a new local into v (f := field{index: index}, with
		// index not used after it) leaves v the only name (issue #87).
		if !c.call && r != v && lc.declared(r) && !lc.params[r] && !f.isParamVar(r) && !f.liveAfter(r, c.at) {
			if ok, _ := sc.newLocal(r); ok {
				continue
			}
		}
		if c.call {
			return false, RuleSummary
		}
		return false, RuleHeap
	}
	if lc.vars[v] {
		if r := lc.rule(v); r != "" {
			return false, r
		}
		return true, ""
	}
	if sc.fresh == nil {
		sc.fresh = lc.f.t.freshLocals(lc.body)
	}
	if !sc.fresh[v] {
		return false, RuleHeap
	}
	return true, ""
}

// storeRule gives the rule for a store of the value e (its result res, for
// a call) into dst (nil if it is not an assignment) at the statement at,
// or "" if the value is new or not used after the store. outer is the
// target of the literal that e is an element of (nil if none): the old
// value of the target moves into the literal (l.head = &Node{Next: l.head}).
func (sc *sharedCopies) storeRule(e ast.Expr, res int, at ast.Node, dst, outer ast.Expr) string {
	lc := sc.lc
	f := lc.f
	t := f.t
	// local gives the rule for a value in the local v.
	local := func(v *types.Var) string {
		if ok, rule := sc.newLocal(v); !ok {
			return rule
		}
		if f.liveAfterStore(v, at) {
			return RuleHeap // two names for new memory
		}
		return "" // a move: the local is not used after the store
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if isNil(t.info, x) {
			return ""
		}
		v, _ := t.info.Uses[x].(*types.Var)
		switch {
		case v == nil:
			return ""
		case isGlobalVar(v), lc.params[v], f.isParamVar(v), !lc.declared(v):
			return RuleHeap // the caller or the rest of the program has it
		}
		return local(v)
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		if sel, ok := x.(*ast.SelectorExpr); ok {
			if s, ok := t.info.Selections[sel]; !ok || s.Kind() != types.FieldVal {
				if _, isVar := t.info.Uses[sel.Sel].(*types.Var); isVar {
					return RuleHeap // a variable of another package
				}
				return ""
			}
		}
		// A move such as l.head = l.head.next, or l.head = &Node{Next:
		// l.head}: the old value of the place has no other name after the
		// store.
		if dst != nil && strings.HasPrefix(types.ExprString(x), types.ExprString(dst)+".") && !t.twoValues(dst) ||
			outer != nil && t.sameValue(x, outer) {
			return ""
		}
		r := f.rootVar(x)
		switch {
		case r == nil:
			if hasCall(t.info, x) {
				return RuleSummary
			}
			return RuleHeap
		case isGlobalVar(r), lc.params[r], f.isParamVar(r), !lc.declared(r):
			return RuleHeap
		}
		return local(r)
	case *ast.SliceExpr:
		// a[i:j] shares the memory of a (issue #87): s.items =
		// s.items[1:] moves the old value of the place.
		if _, ok := t.typeOf(x.X).Underlying().(*types.Slice); !ok {
			return RuleAlias // a part of an array: checkAliasing rejects it
		}
		if dst != nil && types.ExprString(ast.Unparen(x.X)) == types.ExprString(ast.Unparen(dst)) {
			return ""
		}
		return sc.storeRule(x.X, 0, at, nil, outer)
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			// A conversion: []byte(s) makes new memory.
			if len(x.Args) == 1 && mayShare(t.typeOf(x.Args[0])) {
				return sc.storeRule(x.Args[0], 0, at, dst, outer)
			}
			return ""
		}
		if t.isBuiltinAppend(x) && len(x.Args) > 0 {
			// The result can share the memory of the first argument.
			// a = append(a[:i], …) moves the old value of a.
			if dst != nil && t.sameValue(unslice(x.Args[0]), dst) {
				return ""
			}
			return sc.storeRule(x.Args[0], 0, at, nil, nil)
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if _, ok := t.info.Uses[id].(*types.Builtin); ok {
				return "" // make, new: new memory
			}
		}
		args, set := t.sharedArgs(x, res)
		if set[-1] {
			return RuleSummary
		}
		for j, a := range args {
			if !set[j] {
				continue
			}
			at2 := t.typeOf(a)
			if at2 == nil || types.IsInterface(at2) || !mayShare(at2) {
				continue
			}
			a = ast.Unparen(a)
			if u, ok := a.(*ast.UnaryExpr); ok && u.Op == token.AND {
				a = u.X
			}
			// s = f(s), s = f(s[1:]), n = n.next(): the old value of the
			// place has no other name after the store.
			if dst != nil && t.sameValue(unslice(a), dst) {
				continue
			}
			if sc.storeRule(a, 0, at, dst, nil) != "" {
				return RuleSummary // the result can share the memory of a
			}
		}
	}
	return ""
}

// add records that the local v takes the value e (its result res, for a
// call with more than one result) at the statement at.
func (sc *sharedCopies) add(v *types.Var, e ast.Expr, at ast.Node, res int) {
	sc.track(v)
	var cs []copyFrom
	if !sc.rejected[sc.lc.f.t.fset.Position(e.Pos())] {
		cs = sc.origins(e, res)
	}
	if len(cs) == 0 {
		sc.kills[v] = append(sc.kills[v], at)
	}
	for _, c := range cs {
		c.at = at
		sc.copies[v] = append(sc.copies[v], c)
	}
}

func (sc *sharedCopies) track(v *types.Var) {
	if !sc.vars[v] {
		sc.vars[v] = true
		sc.order = append(sc.order, v)
	}
}

// addRange records that v is the value of the range statement r.
func (sc *sharedCopies) addRange(v *types.Var, r *ast.RangeStmt) {
	t := sc.lc.f.t
	ty := t.typeOf(r.X)
	if ty == nil {
		return
	}
	level := t.levels(r.X)
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		level++
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Array); !ok {
			return
		}
		level++
	case *types.Array:
	default:
		return
	}
	root := sc.lc.f.rootVar(r.X)
	if root == nil {
		// range f(…) (issue #68): the value is an element of the result,
		// which can share memory with the arguments, as for xs := f(…)
		// and a range over xs.
		if !rangeCall(t, r) {
			return
		}
		sc.track(v)
		for _, c := range sc.rangeOrigins(r) {
			c.path = append(c.path, "[]")
			c.level += level - t.levels(r.X)
			sc.copies[v] = append(sc.copies[v], c)
		}
		return
	}
	sc.track(v)
	sc.copies[v] = append(sc.copies[v], copyFrom{at: r, root: root, path: append(t.placePath(r.X), "[]"), level: level, src: r.X})
}

// rangeCall tells whether the range expression of r is the result of a
// call (issue #68), or a part of it.
func rangeCall(t *translator, r *ast.RangeStmt) bool {
	return rangeCallOf(t, r.X) != nil
}

// rangeOrigins gives the places that the result of the call of the range
// statement r can share memory with, at r.
func (sc *sharedCopies) rangeOrigins(r *ast.RangeStmt) []copyFrom {
	if sc.rejected[sc.lc.f.t.fset.Position(r.X.Pos())] {
		return nil
	}
	cs := sc.origins(r.X, 0)
	for i := range cs {
		cs[i].at = r
		cs[i].path = append([]string{}, cs[i].path...)
	}
	return cs
}

// checkRangeValue checks the value of a range loop whose elements can
// share memory with another place (issues #68 and #131): a range over a
// call whose result can share memory with an argument, or over a place. In
// Go the value is an element of that memory, and in the model a copy. So a
// write through the value is an error: the model writes only the copy. A
// use of the value, or of a part of it, that can share memory, other than a
// comparison and len or cap (a copy, a store, a return, an argument), is an
// error too, for a range over a call, and for a range over a place in a
// function that writes through a pointer, as for a copy of a pointer
// (checkAliasing). For a range over a place, the check is for a pointer
// value only: the checks of copies follow a slice, a map, and a struct or
// an array value (addRange).
func (sc *sharedCopies) checkRangeValue(r *ast.RangeStmt, call bool, writes []writeAt, seen map[token.Position]bool) {
	f := sc.lc.f
	t := f.t
	id, ok := r.Value.(*ast.Ident)
	if !ok || id.Name == "_" {
		return
	}
	v, _ := t.info.Defs[id].(*types.Var)
	if v == nil || !mayShare(v.Type()) {
		return
	}
	msg, rule := "a write or a copy of the value of a range loop over a call whose result can share memory: in Go the value is an element of that memory, and the model has a copy (read through the value only)", RuleSummary
	if !call {
		if _, ok := v.Type().Underlying().(*types.Pointer); !ok {
			return
		}
		msg, rule = "a write through the pointer that is the value of a range loop, or a copy of it in a function that writes through a pointer: in Go the value points to the memory of the element, and the model has a copy (write through the element, x[i].f = …)", RuleAlias
	}
	for _, w := range writes {
		pos := t.fset.Position(w.n.Pos())
		if !seen[pos] && in(r.Body, w.at) && f.rootVar(w.e) == v && w.level > 0 {
			seen[pos] = true
			t.unsupportedShared(w.n, msg, rule)
		}
	}
	if !call && !f.writesPointer() {
		return
	}
	var stack []ast.Node
	ast.Inspect(r.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		u, ok := n.(*ast.Ident)
		if !ok || t.info.Uses[u] != v {
			return true
		}
		// The largest place of v around the use: v.f, v[i], *v, a part
		// v[i:j], or a call of a method of it.
		var m ast.Expr = u
		i := len(stack) - 2
		for ; i >= 0; i-- {
			p, ok := stack[i].(ast.Expr)
			if !ok || !isPartOf(p, m) {
				break
			}
			m = p
		}
		if ty := t.typeOf(m); ty == nil || !mayShare(ty) {
			return true
		}
		if i >= 0 {
			switch p := stack[i].(type) {
			case *ast.BinaryExpr:
				if p.Op == token.EQL || p.Op == token.NEQ {
					return true
				}
			case *ast.AssignStmt:
				// v = …: a new value of the copy.
				for _, l := range p.Lhs {
					if l == m && m == ast.Expr(u) {
						return true
					}
				}
			case *ast.RangeStmt:
				// for _, x := range v reads the elements of the view. A write
				// through x is a write of a slice in the function, which the
				// check of the call rejects (aliasCall, checkAliasing).
				if _, alias := t.aliasCall(r.X); alias && p.X == m {
					return true
				}
			case *ast.CallExpr:
				if id, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
						return true
					}
				}
				// string(v) copies the bytes: nothing shares the memory of the result.
				if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() && isString(tv.Type) && len(p.Args) == 1 && p.Args[0] == m {
					return true
				}
			}
		}
		pos := t.fset.Position(m.Pos())
		if !seen[pos] {
			seen[pos] = true
			t.unsupportedShared(m, msg, rule)
		}
		return true
	})
}

// isPartOf tells whether p is a place or a method call of m: (m), *m,
// m.f, m[i], m[i:j] or m(…) for a method value m.
func isPartOf(p, m ast.Expr) bool {
	switch p := p.(type) {
	case *ast.ParenExpr:
		return p.X == m
	case *ast.StarExpr:
		return p.X == m
	case *ast.SelectorExpr:
		return p.X == m
	case *ast.IndexExpr:
		return p.X == m
	case *ast.SliceExpr:
		return p.X == m
	case *ast.CallExpr:
		_, sel := m.(*ast.SelectorExpr)
		return p.Fun == m && sel
	}
	return false
}

// checkRanges checks the body of each range loop over a slice, an array or
// a map whose elements can share memory (issues #68 and #131). Go
// evaluates the range expression one time, before the loop. Then it reads
// the elements of a slice from the memory of the slice at each pass, the
// elements of an array from a copy of the array, and the entries of a map
// from the map. The model reads them from a value: the value of the
// result, for a call, and a copy of the place before the loop, for a
// place. So the body must not write the memory past that value: for a
// call, the memory that the result can share with an argument; for a
// place, the memory of its elements; and, through a local copy, the places
// that it is a copy of. The writes are assignments, in-out calls, calls
// whose summary writes the argument, append and the append functions,
// delete, clear and copy. A write of the place itself (t.items = nil) is
// not an error: Go and the model go on with the old value.
//
// A range over a slice variable reads the variable at each pass in the
// model (rangeStmt), so a write of its elements is seen, as in Go. An
// append to it or a call of an append function is still an error, since
// it can move the elements, and so is a write past the elements (x[i].f =
// … for a slice of pointers) if the value of the loop can share that
// memory: Go sees the write through the value, and the model does not.
// The variable itself must not change (rangeStmt). A range with no value
// (for i := range x) reads no element, so it has none of these rules,
// other than for a map. A write of the element
// at the index of the pass, x[i] = … or x[i].f = … with no pointer between
// (thisElem), is not an error either: Go has read that element, and a
// later pass reads another.
func (sc *sharedCopies) checkRanges(writes []writeAt, seen map[token.Position]bool) {
	f := sc.lc.f
	t := f.t
	shrinks := t.bodyShrinks(sc.lc.body)
	ast.Inspect(sc.lc.body, func(n ast.Node) bool {
		r, ok := n.(*ast.RangeStmt)
		if !ok {
			return true
		}
		ty := t.typeOf(r.X)
		if ty == nil || !shareType(ty) {
			return true
		}
		// A range over a slice or an array with no value reads only its
		// length, one time, in Go and in the model.
		if _, isMap := ty.Underlying().(*types.Map); !isMap && (r.Value == nil || isBlank(r.Value)) {
			return true
		}
		call := rangeCall(t, r)
		var direct []copyFrom
		// live: a slice variable that the model reads at each pass.
		var live *types.Var
		if call {
			direct = sc.rangeOrigins(r)
		} else if root := f.rootVar(r.X); root != nil {
			direct = sc.place(r.X)
			if _, ok := ty.Underlying().(*types.Slice); ok && isIdent(r.X) {
				live = root
			}
		}
		var cs []copyFrom
		for _, c := range direct {
			cs = append(cs, c)
			if !sc.vars[c.root] {
				continue
			}
			for _, o := range sc.originsOf(c.root) {
				o.path = append(append([]string{}, o.path...), c.path...)
				o.level += c.level
				cs = append(cs, o)
			}
		}
		if len(cs) > 0 {
			sc.checkRangeValue(r, call, writes, seen)
		}
		// valueShares: the value of the loop can share memory with the
		// element, such as the node that a pointer element points to. A
		// write to that memory through the slice variable (x[i].f = …) is
		// seen through the value in Go, and not in the model.
		valueShares := false
		if id, ok := r.Value.(*ast.Ident); ok && id.Name != "_" {
			if v, _ := t.info.Defs[id].(*types.Var); v != nil && mayShare(v.Type()) {
				valueShares = true
			}
		}
		// moved: the body can give the range expression a new value, so
		// x[i] can be another element of the memory of the loop.
		moved := false
		if !call && len(direct) == 1 {
			d := direct[0]
			for _, w := range writes {
				if in(r.Body, w.at) && f.rootVar(w.e) == d.root && w.level <= d.level && overlaps(d.path, t.placePath(w.e)) {
					moved = true
				}
			}
		}
		msg, rule := "a write in the body of a range loop over a call, to memory that the result of the call can share: in Go the loop reads the elements from that memory, and the model reads them from the value of the call", RuleSummary
		if !call {
			msg, rule = "a write in the body of a range loop to the memory of its elements: in Go the loop reads the elements from that memory at each pass, and the model reads them from a copy before the loop (write after the loop, or range over the indexes)", RuleAlias
			if _, ok := ty.Underlying().(*types.Map); ok {
				msg = "a write in the body of a range loop to the entries of its map: in Go the loop reads the entries from the map at each pass, and the model reads them from a copy before the loop (write after the loop)"
			}
		}
		for _, w := range writes {
			pos := t.fset.Position(w.n.Pos())
			if seen[pos] || !in(r.Body, w.at) {
				continue
			}
			// An append of a called function writes past the length of its
			// slice, and the loop reads elements before it, unless the
			// slice was cut (issue #980).
			if w.call && w.appends && !shrinks {
				continue
			}
			if c, ok := w.n.(*ast.CallExpr); ok && f.returnedAppend(c) {
				continue // it leaves the loop
			}
			// A result with no pointer in it shares only the elements of
			// its slices and maps.
			if !w.elem && noPointers(ty) {
				continue
			}
			root := f.rootVar(w.e)
			if live != nil && root == live && !w.grows && (w.level <= t.levels(r.X)+1 || !valueShares) {
				continue
			}
			path := t.placePath(w.e)
			for _, c := range cs {
				// The argument of a call that appends can be a literal or a
				// result, with the memory in it.
				if lit := w.call && root == nil; !lit && (c.root != root || w.level <= c.level || !overlaps(c.path, path)) {
					continue
				}
				// x[i] = … and x[i].f = … at the index of this pass: Go
				// has read the element, and a later pass reads another.
				if !call && !moved && w.level == c.level+1 && sc.thisElem(r, w.e) {
					continue
				}
				seen[pos] = true
				if live != nil && root == live && !w.grows {
					t.unsupportedShared(w.n, "a write in the body of a range loop to memory that an element of its slice points to, when the value of the loop can point to it too: in Go the value sees the write, and the model has a copy (write through the value, or range over the indexes)", RuleAlias)
				} else {
					t.unsupportedShared(w.n, msg, rule)
				}
				break
			}
		}
		return true
	})
}

// thisElem tells whether the place e is the element of the range statement
// r at the index of the pass, or a field of it: x[i] or x[i].f, with x the
// range expression and i the key of r, which the body does not change.
func (sc *sharedCopies) thisElem(r *ast.RangeStmt, e ast.Expr) bool {
	t := sc.lc.f.t
	key, ok := r.Key.(*ast.Ident)
	if !ok || key.Name == "_" {
		return false
	}
	kv, _ := t.info.Defs[key].(*types.Var)
	if kv == nil {
		return false
	}
	e = ast.Unparen(e)
	for {
		sel, ok := e.(*ast.SelectorExpr)
		if !ok {
			break
		}
		e = ast.Unparen(sel.X)
	}
	ix, ok := e.(*ast.IndexExpr)
	if !ok || types.ExprString(ix.X) != types.ExprString(r.X) {
		return false
	}
	if _, ok := t.typeOf(ix.X).Underlying().(*types.Slice); !ok {
		return false
	}
	id, ok := ast.Unparen(ix.Index).(*ast.Ident)
	if !ok || t.info.Uses[id] != kv {
		return false
	}
	changed := false
	ast.Inspect(r.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if id, ok := ast.Unparen(l).(*ast.Ident); ok && t.info.Uses[id] == kv {
					changed = true
				}
			}
		case *ast.IncDecStmt:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); ok && t.info.Uses[id] == kv {
				changed = true
			}
		case *ast.UnaryExpr:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); ok && n.Op == token.AND && t.info.Uses[id] == kv {
				changed = true
			}
		}
		return true
	})
	return !changed
}

// origins gives the places that a value e (its result res, for a call)
// can share memory with, with no statement.
func (sc *sharedCopies) origins(e ast.Expr, res int) []copyFrom {
	f := sc.lc.f
	t := f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if isNil(t.info, x) {
			return nil
		}
		// b := a for a slice or a map is a move or a copy that is not
		// written (issue #87): this check follows it. A copy of a
		// pointer has rules of its own (checkAliasing).
		if vt := t.typeOf(x); vt == nil || !shareType(vt) {
			return nil
		}
		return sc.place(x)
	case *ast.SliceExpr:
		// a[i:j] shares the elements of a (issue #87).
		if _, ok := t.typeOf(x.X).Underlying().(*types.Slice); ok {
			return sc.origins(x.X, 0)
		}
		return nil
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		if _, ok := t.info.Types[x]; !ok {
			return nil
		}
		if et := t.typeOf(x); et == nil || !shareType(et) {
			return nil
		}
		return sc.place(x)
	case *ast.CompositeLit:
		var out []copyFrom
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			if et := t.typeOf(el); et != nil && shareType(et) {
				out = append(out, sc.origins(el, 0)...)
			}
		}
		return out
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			if len(x.Args) == 1 {
				return sc.origins(x.Args[0], 0) // a conversion
			}
			return nil
		}
		if t.isBuiltinAppend(x) && len(x.Args) > 0 {
			// The result shares the memory of the first argument, and
			// can be longer (issue #87); checkStores checks the values
			// that it appends.
			out := sc.origins(x.Args[0], 0)
			for i := range out {
				out[i].longer = true
			}
			return out
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if _, ok := t.info.Uses[id].(*types.Builtin); ok {
				return nil // make, new: new memory
			}
		}
		args, set := t.sharedArgs(x, res)
		var out []copyFrom
		for j, a := range args {
			if !set[j] {
				continue
			}
			at := t.typeOf(a)
			if at == nil || types.IsInterface(at) || !mayShare(at) {
				continue
			}
			a = ast.Unparen(a)
			addr := false
			if u, ok := a.(*ast.UnaryExpr); ok && u.Op == token.AND {
				a, addr = u.X, true
			}
			cs := sc.place(a)
			if len(cs) == 0 {
				cs = sc.origins(a, 0) // f([][]int{x, y}), f(g(x))
			}
			for _, c := range cs {
				if addr {
					c.level-- // &x: the result can point to x itself
				}
				c.call = true
				out = append(out, c)
			}
		}
		return out
	}
	return nil
}

// place gives the place e as an origin. Its root can be a local that is a
// copy itself: originsOf follows it.
func (sc *sharedCopies) place(e ast.Expr) []copyFrom {
	f := sc.lc.f
	root := f.rootVar(e)
	if root == nil {
		return nil
	}
	return []copyFrom{{root: root, path: f.t.placePath(e), level: f.t.levels(e), src: e}}
}

// originsOf gives the places that the local v is a copy of, and through
// the locals that it is a copy of, the places that they are copies of
// (t := *p; x := t.items: x is a copy of t.items and of p.items). It is
// called after all the copies of the body are known.
func (sc *sharedCopies) originsOf(v *types.Var) []copyFrom {
	if c, ok := sc.memo[v]; ok {
		return c
	}
	if sc.busy[v] {
		return nil
	}
	sc.busy[v] = true
	var out []copyFrom
	for _, c := range sc.copies[v] {
		if c.root == v {
			continue // s = f(s): the old value has no other name
		}
		out = append(out, c)
		if !sc.vars[c.root] {
			continue
		}
		for _, o := range sc.originsOf(c.root) {
			o.path = append(append([]string{}, o.path...), c.path...)
			o.level += c.level
			o.call = o.call || c.call
			o.longer = o.longer || c.longer
			o.at, o.src = c.at, c.src
			out = append(out, o)
		}
	}
	delete(sc.busy, v)
	sc.memo[v] = out
	return out
}

// placePath gives the fields of the place e from its root: ".f" for a
// field and "[]" for an element.
func (t *translator) placePath(e ast.Expr) []string {
	var rev []string
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[x]; !ok || s.Kind() != types.FieldVal {
				return reverse(rev)
			}
			rev = append(rev, "."+x.Sel.Name)
			e = x.X
		case *ast.IndexExpr:
			rev = append(rev, "[]")
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			e = x.X
		default:
			return reverse(rev)
		}
	}
}

func reverse(s []string) []string {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
	return s
}

// overlaps tells whether two paths from one root can reach the same
// memory: no two fields at the same step differ.
func overlaps(a, b []string) bool {
	for i := 0; i < len(a) && i < len(b); i++ {
		if a[i] != b[i] && a[i] != "[]" && b[i] != "[]" {
			return false
		}
	}
	return true
}

// after tells whether the write w can run after the copy c of v
// (runsAfter): later in the text, in the body of the range statement of
// the copy, or in a loop around both that does not declare v. Later in the
// text, and with no such loop, it does not if w is in the other branch of
// an if, or if v or the place takes a new value between them.
func (sc *sharedCopies) after(v *types.Var, c copyFrom, w writeAt) bool {
	f := sc.lc.f
	if r, ok := c.at.(*ast.RangeStmt); ok && in(r.Body, w.at) && !f.facts().gotos {
		// Each pass gives v a new value.
		return !sc.killed(v, r.Body, w)
	}
	if !f.runsAfter(v, c.at, w.at) {
		return false
	}
	if f.facts().gotos || f.repeats(v, c.at, w.at) || w.at.Pos() < c.at.End() {
		return true // in a loop around both
	}
	if lit := f.litOf(w.at); lit != nil && !in(lit, c.at) {
		return true
	}
	return !f.otherBranch(c.at, w.at) && !sc.killed(v, c.at, w) && !sc.placeSet(c, w)
}

// unslice gives the slice x of x[i:j], x[i:j][k:], or e itself.
func unslice(e ast.Expr) ast.Expr {
	for {
		se, ok := ast.Unparen(e).(*ast.SliceExpr)
		if !ok {
			return ast.Unparen(e)
		}
		e = se.X
	}
}

// newValue tells whether e makes new memory: nil, a literal, &T{…}, make,
// new, or a conversion of one of them.
func newValue(t *translator, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		_, ok := ast.Unparen(x.X).(*ast.CompositeLit)
		return ok && x.Op == token.AND
	case *ast.CallExpr:
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				return b.Name() == "make" || b.Name() == "new"
			}
		}
	}
	return newSlice(t, e)
}

// placeKey gives the text of a place of fields (p.items, *p, t.inner.m),
// or "" for a variable or a place with an index, whose value can change.
func placeKey(e ast.Expr) string {
	for x := e; ; {
		switch y := ast.Unparen(x).(type) {
		case *ast.SelectorExpr:
			x = y.X
		case *ast.StarExpr:
			x = y.X
		case *ast.Ident:
			if x == e {
				return ""
			}
			return types.ExprString(e)
		default:
			return ""
		}
	}
}

// placeSet tells whether the place that c copies takes another value after
// the copy and before the write w, in a statement of a block around w, as
// in x := d.m; d.m = nil: the place shares no memory with the copy then.
func (sc *sharedCopies) placeSet(c copyFrom, w writeAt) bool {
	k := placeKey(c.src)
	if k == "" {
		return false
	}
	return sc.inBlockBetween(sc.sets[k], c.at, w)
}

// inBlockBetween tells whether one of the statements ks is after the node
// at and before the write w, in a block around w.
func (sc *sharedCopies) inBlockBetween(ks []ast.Node, at ast.Node, w writeAt) bool {
	f := sc.lc.f
	if f.fd == nil || f.fd.Body == nil {
		return false
	}
	s := f.facts()
	for _, k := range ks {
		if k.Pos() < at.End() || k.End() > w.at.Pos() {
			continue
		}
		switch b := s.parent[k].(type) {
		case *ast.BlockStmt, *ast.CaseClause, *ast.CommClause:
			if w.at.Pos() >= b.Pos() && w.at.End() <= b.End() {
				return true
			}
		}
	}
	return false
}

// killed tells whether v takes a new value after the node at and before
// the write w, in a statement of a block around w: then w does not reach
// the memory of the copy.
func (sc *sharedCopies) killed(v *types.Var, at ast.Node, w writeAt) bool {
	return sc.inBlockBetween(sc.kills[v], at, w)
}

// check gives the rule for the write w if it writes memory that a copy
// shares and the model and Go can differ, else "". through: the write is
// through the copy.
func (sc *sharedCopies) check(w writeAt) (rule string, through bool) {
	if w.call && w.appends {
		return "", false // only a longer name sees it: checkPairs
	}
	f := sc.lc.f
	t := f.t
	root := f.rootVar(w.e)
	path := t.placePath(w.e)
	// A write through the place that a copy was copied from, where the
	// copy is read after the write.
	for _, v := range sc.order {
		if v == root {
			continue
		}
		for _, c := range sc.originsOf(v) {
			if c.root != root || w.level <= c.level || !overlaps(c.path, path) || !sc.after(v, c, w) {
				continue
			}
			// An append writes past the length of the place: only a copy
			// that can be longer sees it (b := append(a, v), or the
			// result of a call, which can be one).
			if w.appends && !c.longer && !c.call {
				continue
			}
			// A copy with no pointer in it shares only the elements of
			// its slices and maps.
			if !w.elem && noPointers(v.Type()) {
				continue
			}
			if !sc.lc.live(v, w.at) {
				continue
			}
			if c.call {
				return RuleSummary, false
			}
			return RuleHeap, false
		}
	}
	// A write through a copy of a slice or a map to its elements, where
	// the place it was copied from is read after the write or lives on.
	// An append through a slice of a struct copy (s.items = append(s.items,
	// v)) is such a write too: a longer slice of the place can see it.
	if root == nil || !sc.vars[root] || !isRefType(root.Type()) && !w.appends || w.level < 1 {
		return "", false
	}
	for _, c := range sc.originsOf(root) {
		if !sc.after(root, c, w) {
			continue
		}
		r := c.root
		switch {
		case c.call:
			return RuleSummary, true // a fact about the function
		case isGlobalVar(r), sc.lc.params[r], f.isParamVar(r), !sc.lc.declared(r):
			return RuleHeap, true // the caller or the rest of the program has it
		case sc.originLive(r, c, w):
			return RuleHeap, true
		}
	}
	return "", false
}

// originLive tells whether the local r, which the copy c was copied from,
// can be read after the write w through the copy. If w is in a later pass
// of a loop that declares r (the copy is after w in the text), the r of
// that pass is a new variable: the r of the copy is live only if it is read
// after the copy, in its own pass.
func (sc *sharedCopies) originLive(r *types.Var, c copyFrom, w writeAt) bool {
	f := sc.lc.f
	if w.at.Pos() < c.at.End() && !f.facts().gotos {
		for _, l := range f.facts().loops {
			if declares(l, r) && in(l, c.at) && in(l, w.at) {
				return f.liveAfter(r, c.at)
			}
		}
	}
	return sc.lc.live(r, w.at)
}

// sharedArgs gives the arguments of the call c (the receiver first) and
// the set of their indices whose memory its result res can share, with -1
// for the memory of the rest of the program. A function of the standard
// library gives new values (a result that shares memory, as
// bytes.TrimSpace, is an error of its own: aliasCall). For a function of
// the package, resultShares tells. The result of a function of another
// package of the program, of a function value or of a method of an
// interface can share the memory of each argument.
func (t *translator) sharedArgs(c *ast.CallExpr, res int) ([]ast.Expr, map[int]bool) {
	args := c.Args
	fn := t.callee(c)
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
		}
	}
	all := func() map[int]bool {
		m := map[int]bool{-1: true}
		for i := range args {
			m[i] = true
		}
		return m
	}
	if fn == nil {
		return args, all()
	}
	// bytes.TrimSpace, b.Bytes(): in Go the result shares the memory of
	// the argument (issue #87).
	if _, ok := t.aliasCall(c); ok {
		return args, all()
	}
	fn = fn.Origin()
	if isPkgFunc(t.info, c, "slices", "MaxFunc") || isPkgFunc(t.info, c, "slices", "MinFunc") {
		// The result is an element of the slice (issue #1024).
		return args, map[int]bool{0: true}
	}
	if fn.Pkg() == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
		return args, nil
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return args, all()
	}
	rs, ok := t.resSharesOf(fn)
	switch {
	case !ok:
		return args, all()
	case res >= len(rs):
		return args, nil
	case sig.Variadic():
		// The arguments past the last parameter are its elements
		// (issue #88), or the slice itself with f(a...).
		last := len(allParams(sig)) - 1
		set := map[int]bool{}
		for k := range rs[res] {
			set[k] = true
		}
		for j := last + 1; j < len(args); j++ {
			if rs[res][last] {
				set[j] = true
			}
		}
		return args, set
	}
	return args, rs[res]
}

// resSharesOf gives resShares of a function of the program, which is its own
// origin.
func (t *translator) resSharesOf(fn *types.Func) ([]map[int]bool, bool) {
	if fn.Pkg() != t.pkg {
		t.depInOut(fn) // analyses the package
		rs, ok := t.opts.depRes[fn.Pkg().Path()][funcKey(fn)]
		return rs, ok
	}
	if t.resShares == nil {
		t.findResShares()
	}
	rs, ok := t.resShares[fn]
	return rs, ok
}

// resultShares tells whether the result of the call c can share the memory
// of an argument or of a variable of the package (see sharedArgs).
func (t *translator) resultShares(c *ast.CallExpr) bool {
	return t.resultSharesN(c, 0)
}

// resultSharesN tells whether the result res of the call c can share the
// memory of an argument or of a variable of the package.
func (t *translator) resultSharesN(c *ast.CallExpr, res int) bool {
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		return false // a conversion
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if _, ok := t.info.Uses[id].(*types.Builtin); ok {
			return t.isBuiltinAppend(c) // the memory of its first argument
		}
	}
	args, set := t.sharedArgs(c, res)
	if set[-1] {
		return true
	}
	for j, a := range args {
		if at := t.typeOf(a); set[j] && at != nil && !types.IsInterface(at) && mayShare(at) {
			return true
		}
	}
	return false
}

// These flags distinguish known origins from unknown storage. A known
// origin also sets -1 for the other ownership checks.
const (
	sharesPackageStorage  = -2
	sharesCapturedStorage = -3
)

// findResShares computes resShares: for each function of the package and
// each of its results, the parameters (the receiver is 0) whose memory the
// result can share, and the flags for storage outside the parameters. A result shares
// memory if a return gives a place of a parameter (return t.items, return
// *p), a literal with one in it (return Iterator{list: l}), a local that
// takes such a value (also into a field or an element, or with append), or
// the result of a call that can share memory with such a value. It is the least fixed point over the calls of the package.
func (t *translator) findResShares() {
	t.resShares = map[*types.Func][]map[int]bool{}
	var fds []*ast.FuncDecl
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					fds = append(fds, fd)
					n := fn.Type().(*types.Signature).Results().Len()
					rs := make([]map[int]bool, n)
					for i := range rs {
						rs[i] = map[int]bool{}
					}
					t.resShares[fn] = rs
				}
			}
		}
	}
	for _, fd := range fds {
		if !docHas(fd.Doc, "//lean:trusted") {
			continue
		}
		// The result of a trusted function (trustedbody.go).
		fn := t.info.Defs[fd.Name].(*types.Func)
		for k, use := range t.paramUses[fn] {
			for i, set := range t.resShares[fn] {
				if use&(usedWrite|usedResult|usedHidden) != 0 && mayHold(fn.Type().(*types.Signature).Results().At(i).Type()) {
					set[k] = true
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			fn := t.info.Defs[fd.Name].(*types.Func)
			rs := t.resShares[fn]
			for i, set := range t.returnsShared(fd.Body, fd.Type, fn.Type().(*types.Signature)) {
				for k := range set {
					if !rs[i][k] {
						rs[i][k] = true
						changed = true
					}
				}
			}
		}
	}
}

// checkPackageResults rejects returning a value that exposes package
// storage. The caller could change the package through the result, but
// the value model would give it a copy (issue #695).
func (f *funcCtx) checkPackageResults() {
	t := f.t
	if t.resShares == nil {
		t.findResShares()
	}
	t.checkResultStorage(f.fd, f.sig, t.resShares[t.funcObj(f.fd)])
}

func (t *translator) checkResultStorage(at ast.Node, sig *types.Signature, shares []map[int]bool) {
	for i, set := range shares {
		ty := sig.Results().At(i).Type()
		if !mayShare(ty) || isError(ty) {
			continue
		}
		if set[sharesPackageStorage] {
			t.unsupportedShared(at, "a result that shares memory with a package variable (return a copy of the storage)", RuleSummary)
			return
		}
		if set[sharesCapturedStorage] {
			t.unsupportedShared(at, "a function literal result that shares memory with a captured variable (return a copy of the storage)", RuleSummary)
			return
		}
	}
}

// returnsShared gives, for each result, the parameters and other places whose
// memory a return can share (see findResShares).
func (t *translator) returnsShared(body *ast.BlockStmt, ft *ast.FuncType, sig *types.Signature) []map[int]bool {
	fl := t.newBodyShareFlow(body, ft, sig, false)
	nres := sig.Results().Len()
	out := make([]map[int]bool, nres)
	for i := range out {
		out[i] = map[int]bool{}
	}
	type ret struct {
		e      ast.Expr
		res, i int // the result res of e gives the result i of fd
	}
	var results []ret
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			if len(n.Results) == nres {
				for i, r := range n.Results {
					results = append(results, ret{r, 0, i})
				}
			} else if len(n.Results) == 1 {
				for i := 0; i < nres; i++ {
					results = append(results, ret{n.Results[0], i, i}) // return f()
				}
			}
		}
		return true
	})
	// A bare return gives the named results.
	k := 0
	if ft.Results != nil {
		for _, fl := range ft.Results.List {
			if len(fl.Names) == 0 {
				k++
			}
			for _, id := range fl.Names {
				results = append(results, ret{id, 0, k})
				k++
			}
		}
	}
	for _, r := range results {
		if r.i < nres {
			// The type of the result: an error or a number shares no
			// memory.
			if mayHold(sig.Results().At(r.i).Type()) {
				fl.shares(r.e, r.res, out[r.i], map[*types.Var]bool{})
			}
		}
	}
	return out
}

// shareFlow follows the values that the variables of a function take, to
// tell which parameters (the receiver is 0) the memory of an expression can
// share, and -1 for a variable of the package or memory that it cannot
// follow (findResShares, findKeeps).
type shareFlow struct {
	t    *translator
	body *ast.BlockStmt
	// Named results are local variables declared just before the body.
	localsFrom token.Pos
	// index gives the index of each parameter.
	index map[*types.Var]int
	// srcs are the values that each variable takes (with the result, for a
	// call with more than one); a range gives its X. A parameter that takes
	// a new value (a = b) has its sources too.
	srcs map[*types.Var][]flowSrc
	// calls gives the call of each function expression (parentCall).
	calls map[ast.Expr]*ast.CallExpr
	// ifaces: follow memory also through a value of an interface type. No
	// write goes through one, but a method of it can append to a slice in it
	// (growth, issue #980).
	ifaces bool
}

// skips tells whether the flow does not follow a value of the type ty in a
// literal, a store or an append.
func (fl *shareFlow) skips(ty types.Type) bool {
	_, param := types.Unalias(ty).(*types.TypeParam)
	return !fl.ifaces && !param && types.IsInterface(ty)
}

type flowSrc struct {
	e   ast.Expr
	res int
}

func (t *translator) newShareFlow(fd *ast.FuncDecl, fn *types.Func) *shareFlow {
	return t.newBodyShareFlow(fd.Body, fd.Type, fn.Type().(*types.Signature), false)
}

func (t *translator) newBodyShareFlow(body *ast.BlockStmt, ft *ast.FuncType, sig *types.Signature, ifaces bool) *shareFlow {
	fl := &shareFlow{t: t, ifaces: ifaces, body: body, index: map[*types.Var]int{}, srcs: map[*types.Var][]flowSrc{}}
	fl.localsFrom = body.Pos()
	if ft.Results != nil {
		fl.localsFrom = ft.Results.Pos()
	}
	for k, p := range allParams(sig) {
		fl.index[p] = k
	}
	srcs := fl.srcs
	obj := fl.obj
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				id, ok := ast.Unparen(l).(*ast.Ident)
				if !ok {
					// A store into a field or an element of a local
					// (s.items = t.items; return s): the local holds the
					// value (issue #104).
					// An interface value holds no memory that a write
					// goes through.
					if lt := t.typeOf(l); lt == nil || fl.skips(lt) {
						continue
					}
					id, _ = t.placeRoot(l)
					if id == nil {
						continue
					}
				}
				if v := obj(id); v != nil {
					if len(n.Lhs) == len(n.Rhs) {
						srcs[v] = append(srcs[v], flowSrc{n.Rhs[i], 0})
					} else if len(n.Rhs) == 1 {
						srcs[v] = append(srcs[v], flowSrc{n.Rhs[0], i})
					}
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if v := obj(id); v != nil {
					if len(n.Values) == len(n.Names) {
						srcs[v] = append(srcs[v], flowSrc{n.Values[i], 0})
					} else if len(n.Values) == 1 {
						srcs[v] = append(srcs[v], flowSrc{n.Values[0], i})
					}
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, ok := e.(*ast.Ident); ok {
					if v := obj(id); v != nil {
						srcs[v] = append(srcs[v], flowSrc{n.X, 0})
					}
				}
			}
		case *ast.TypeSwitchStmt:
			// switch v := x.(type): each v takes the value of x.
			if a, ok := n.Assign.(*ast.AssignStmt); ok && len(a.Rhs) == 1 {
				for _, c := range n.Body.List {
					if v, ok := t.info.Implicits[c].(*types.Var); ok {
						srcs[v] = append(srcs[v], flowSrc{a.Rhs[0], 0})
					}
				}
			}
		}
		return true
	})
	return fl
}

func (fl *shareFlow) obj(id *ast.Ident) *types.Var {
	if v, ok := fl.t.info.Defs[id].(*types.Var); ok {
		return v
	}
	v, _ := fl.t.info.Uses[id].(*types.Var)
	return v
}

func (fl *shareFlow) local(v *types.Var) bool {
	return v.Pos() >= fl.localsFrom && v.Pos() < fl.body.End()
}

func (fl *shareFlow) sharesVar(v *types.Var, out map[int]bool, busy map[*types.Var]bool) {
	switch {
	case v == nil || busy[v]:
		return
	case !fl.local(v):
		k, ok := fl.index[v]
		if !ok {
			if mayHold(v.Type()) {
				out[-1] = true
				if isGlobalVar(v) {
					out[sharesPackageStorage] = true
				} else {
					out[sharesCapturedStorage] = true
				}
			}
			return
		}
		out[k] = true
		// A parameter that takes another value (a = b) can share it too.
	}
	busy[v] = true
	for _, s := range fl.srcs[v] {
		fl.shares(s.e, s.res, out, busy)
	}
}

// shares adds to out the parameters whose memory the result res of e can
// share.
func (fl *shareFlow) shares(e ast.Expr, res int, out map[int]bool, busy map[*types.Var]bool) {
	t := fl.t
	if tv, ok := t.info.Types[e]; ok && tv.Type != nil {
		if _, tuple := tv.Type.(*types.Tuple); !tuple && !mayHold(tv.Type) {
			return
		}
	}
	if tv, ok := t.info.Types[e]; ok && tv.Type != nil {
		if _, isFunc := tv.Type.Underlying().(*types.Signature); isFunc {
			// A function value holds the memory of the variables that
			// it uses: a function literal or a method value made here,
			// or the result of a call. A function value read from a
			// place holds what it held already. A parameter holds what
			// the caller gave, so a function that stores it keeps the
			// parameter (issue #91), and the caller checks what it
			// gives (checkFuncEscapes).
			switch x := ast.Unparen(e).(type) {
			case *ast.FuncLit, *ast.CallExpr:
			case *ast.SelectorExpr:
				if s, ok := t.info.Selections[x]; !ok || s.Kind() != types.MethodVal {
					return
				}
			case *ast.Ident:
				v, ok := t.info.Uses[x].(*types.Var)
				if !ok {
					return
				}
				if _, param := fl.index[v]; !param && !fl.local(v) {
					return
				}
			default:
				return
			}
		}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		// A function literal holds the variables around it that it uses
		// (issue #88).
		ast.Inspect(x.Body, func(m ast.Node) bool {
			if id, ok := m.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && (v.Pos() < x.Pos() || v.Pos() >= x.End()) {
					fl.sharesVar(v, out, busy)
				}
			}
			return true
		})
	case *ast.Ident:
		v, _ := t.info.Uses[x].(*types.Var)
		if v == nil {
			v, _ = t.info.Defs[x].(*types.Var)
		}
		fl.sharesVar(v, out, busy)
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		if sel, ok := x.(*ast.SelectorExpr); ok {
			if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
				fl.shares(sel.X, 0, out, busy) // a method value holds x
				return
			}
			if _, isVar := t.info.Uses[sel.Sel].(*types.Var); !isVar {
				return // a function or a constant
			}
		}
		id, _ := t.placeRoot(x)
		if id == nil {
			out[-1] = true // a place in the result of a call
			return
		}
		v, _ := t.info.Uses[id].(*types.Var)
		fl.sharesVar(v, out, busy)
	case *ast.SliceExpr:
		if _, array := t.typeOf(x.X).Underlying().(*types.Array); array {
			fl.nonlocalPlace(x.X, out)
		}
		fl.shares(x.X, 0, out, busy)
	case *ast.TypeAssertExpr:
		fl.shares(x.X, 0, out, busy)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			fl.nonlocalPlace(x.X, out)
			fl.shares(x.X, 0, out, busy)
		}
	case *ast.CompositeLit:
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			// An interface value holds no memory that a write goes
			// through, as in append.
			if et := t.typeOf(el); et != nil && fl.skips(et) {
				continue
			}
			fl.shares(el, 0, out, busy)
		}
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			if len(x.Args) == 1 {
				fl.shares(x.Args[0], 0, out, busy)
			}
			return
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				if b.Name() == "append" {
					// The result has the memory of the first
					// argument and the values of the others.
					for i, a := range x.Args {
						at := t.typeOf(a)
						if i > 0 && x.Ellipsis.IsValid() && at != nil {
							// append(s, b...) copies the elements of b.
							if st, ok := at.Underlying().(*types.Slice); ok {
								at = st.Elem()
							} else {
								at = nil // a string
							}
						}
						// An interface value holds no memory that a
						// write goes through.
						if i == 0 || at != nil && !fl.skips(at) && mayHold(at) {
							fl.shares(a, 0, out, busy)
						}
					}
				}
				return
			}
		}
		args, set := t.sharedArgs(x, res)
		if set[-1] {
			out[-1] = true
		}
		if set[sharesPackageStorage] {
			out[sharesPackageStorage] = true
		}
		if set[sharesCapturedStorage] {
			out[sharesCapturedStorage] = true
		}
		for j, a := range args {
			if set[j] {
				fl.shares(a, 0, out, busy)
			}
		}
	}
}

// nonlocalPlace gives the alias flags for a view or address of a package
// or captured variable. A value copy of that variable can contain no shared data
// (for example, an array of bytes) and still have such a place.
func (fl *shareFlow) nonlocalPlace(e ast.Expr, out map[int]bool) {
	id, _ := fl.t.placeRoot(e)
	if id == nil {
		return
	}
	if v := fl.obj(id); v != nil && isGlobalVar(v) {
		out[-1] = true
		out[sharesPackageStorage] = true
	} else if v != nil && !fl.local(v) {
		if _, param := fl.index[v]; !param {
			out[-1] = true
			out[sharesCapturedStorage] = true
		}
	}
}

// noPointers: a type whose values hold no pointer, interface or function,
// only numbers, strings, slices, maps, structs and arrays of them.
func noPointers(ty types.Type) bool {
	return noPointersN(ty, 8)
}

func noPointersN(ty types.Type, depth int) bool {
	if depth == 0 {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Slice:
		return noPointersN(u.Elem(), depth-1)
	case *types.Array:
		return noPointersN(u.Elem(), depth-1)
	case *types.Map:
		return noPointersN(u.Key(), depth-1) && noPointersN(u.Elem(), depth-1)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !noPointersN(u.Field(i).Type(), depth-1) {
				return false
			}
		}
		return true
	}
	return false
}
