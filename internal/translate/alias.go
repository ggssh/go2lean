package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
)

// Aliases to a known place (issue #86, docs/design/shared-memory.md 3.2).
//
// In a function that writes, a new name for a known place is the place:
//
//	p := &x        // p is the place x
//	e := &a[i]     // e is the place a[i0], with i0 the value of i now
//	n := l.head    // n is the place l.head (a pointer value)
//	b := a[i:j]    // b is the place a[i0:j0]
//
// Before the checks and the translation, rewriteAliases rewrites the body:
// each use of the alias becomes the place (p.f becomes x.f, *p becomes x,
// b[k] becomes a[i0:j0][k], n.Val becomes l.head.Val), and the declaration
// of the alias becomes the declaration of the indexes i0 and j0, and a read
// of the place, so that the program panics where Go panics. The rewritten
// body is Go with the same meaning, and the checks of shared memory and the
// translation see it as if the programmer had written the place at each
// use: a write through the alias is a write to the place, and a copy of the
// place is a copy that the checks follow.
//
// The rewrite has the same meaning as the program only while the place is
// the same memory. rewriteAliases rewrites an alias only if:
//
//   - the alias is a local that is declared with its value and never set
//     again, its address is not taken, and it is not used in a function
//     literal, a defer or a go statement;
//   - each use reads through the alias (p.f, *p, b[k], len(b)), writes
//     through it, compares it with nil, or is an argument of a call; a
//     return, a copy or a store of the alias would be a second name that
//     the rewrite cannot follow;
//   - the root of the place is a local or a parameter, and the path has no
//     call, no array and no part of a slice before its end;
//   - no statement that can run between the declaration and a use writes a
//     step of the path that the place depends on: the root or a prefix of
//     the path before a pointer, an index or a part (l.head = m while n
//     lives; a = append(a, v) while b lives; s = t while p := &s.items[0]
//     lives), and for n := l.head the place itself. A write through the
//     path (l.head.Val = 1, a[k] = v) is not such a write. A call that
//     writes an argument writes all of it.
//
// It rewrites only the aliases that the checks reject now: &x, a copy of a
// pointer in a function that writes through a pointer, and a part of a slice
// in a function that writes a slice. So the code that go2lean translates now
// keeps its translation.

// aliasKind is the form of an alias.
type aliasKind int

const (
	aliasAddr aliasKind = iota // p := &x.f
	aliasPtr                   // n := l.head
	aliasPart                  // b := a[i:j]
)

// alias is an alias that rewriteAliases may rewrite.
type alias struct {
	kind  aliasKind
	v     *types.Var
	id    *ast.Ident // the name in the declaration
	def   ast.Stmt   // the declaration: an assignment or a var statement
	value ast.Expr   // the value in the declaration
	place ast.Expr   // x.f for &x.f; the value for the other forms
	// frozen are the indexes and bounds of the place that are not
	// constants: each gets a new local with its value at the declaration.
	frozen []ast.Expr
}

// isPointerExpr tells if go/types records a pointer type for e. It records
// no type for the v.(type) of a type switch.
func (t *translator) isPointerExpr(e ast.Expr) bool {
	tv, ok := t.info.Types[e]
	if !ok || tv.Type == nil {
		return false
	}
	_, ok = tv.Type.Underlying().(*types.Pointer)
	return ok && !isHeapPtr(tv.Type)
}

// fresh tells whether e makes a pointer that nothing else has: &T{…},
// new(T), nil, the result of a call that shares no memory of its arguments
// (findResShares), or a local that holds only such values.
func (f *funcCtx) fresh(e ast.Expr) bool {
	t := f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return true // {…} for &T{…} in a literal of pointers
	case *ast.UnaryExpr:
		return x.Op == token.AND
	case *ast.CallExpr:
		// A result that is a place of an argument is not new (issue #88).
		return !t.resultShares(x)
	case *ast.Ident:
		if _, ok := t.info.Uses[x].(*types.Nil); ok {
			return true
		}
		return f.freshLocals()[t.info.Uses[x]]
	}
	return false
}

// freshLocals gives the local pointer variables that hold only new
// pointers.
func (f *funcCtx) freshLocals() map[types.Object]bool {
	s := f.facts()
	if s.freshLocals != nil {
		return s.freshLocals
	}
	t := f.t
	s.freshLocals = map[types.Object]bool{}
	assigned := map[types.Object][]ast.Expr{}
	var order []types.Object
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && len(as.Lhs) == len(as.Rhs) {
			for i, l := range as.Lhs {
				if id, ok := l.(*ast.Ident); ok {
					o := t.info.Defs[id]
					if o == nil {
						o = t.info.Uses[id]
					}
					if _, seen := assigned[o]; !seen {
						order = append(order, o)
					}
					assigned[o] = append(assigned[o], as.Rhs[i])
				}
			}
		}
		return true
	})
	for _, o := range order {
		if o == nil {
			continue // the blank identifier
		}
		if _, isParam := f.paramNames[o]; isParam {
			continue
		}
		if _, ok := o.Type().Underlying().(*types.Pointer); !ok {
			continue
		}
		all := true
		for _, r := range assigned[o] {
			if !f.fresh(r) {
				all = false
			}
		}
		s.freshLocals[o] = all
	}
	return s.freshLocals
}

// freshAt: e is fresh, and if it is a local, the local is not read after
// the statement at: else the copy is a second name for its memory (issue
// #104).
func (f *funcCtx) freshAt(e ast.Expr, at ast.Node) bool {
	if !f.fresh(e) {
		return false
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && at != nil {
		if v, ok := f.t.info.Uses[id].(*types.Var); ok && f.freshLocals()[v] && f.liveAfterStore(v, at) {
			return false
		}
	}
	return true
}

// writesPointer tells whether the function writes through a pointer: an
// assignment changes memory behind a pointer, or a call writes a pointer
// argument.
func (f *funcCtx) writesPointer() bool {
	t := f.t
	writes := false
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if t.sharedRoot(l) != nil && t.throughPointer(l) {
					writes = true
				}
			}
		case *ast.IncDecStmt:
			if t.sharedRoot(n.X) != nil && t.throughPointer(n.X) {
				writes = true
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				if b, _, ok := f.borrowOf(n, a); ok {
					// A place (issue #85): &x writes x, not memory behind
					// a pointer, unless the place is behind one.
					if t.throughPointer(b.place) || !b.addr && t.isPointerExpr(b.place) {
						writes = true
					}
					continue
				}
				if t.isPointerExpr(a) {
					writes = true
				}
			}
		}
		return true
	})
	return writes
}

// writesSliceOrArrayMem tells whether the function changes slice storage
// or an inline array. An array write restricts views of arrays, while an
// unrelated slice header can still be re-sliced.
func (f *funcCtx) writesSliceOrArrayMem() (writesSlice, writesArray bool) {
	t := f.t
	isSlice := func(e ast.Expr) bool {
		ty := t.info.Types[e].Type
		if ty == nil {
			return false
		}
		_, ok := ty.Underlying().(*types.Slice)
		return ok
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if ix, ok := ast.Unparen(l).(*ast.IndexExpr); ok && isSlice(ix.X) {
					writesSlice = true
				}
				if touchesInlineArray(t, l) {
					writesArray = true
				}
			}
			for _, r := range n.Rhs {
				if c, ok := ast.Unparen(r).(*ast.CallExpr); ok {
					if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok && id.Name == "append" {
						writesSlice = true
					}
					// slices.Insert, slices.Delete and append functions
					// write the memory of their slice argument, as append.
					if callee := t.calledFunc(c); callee != nil {
						if _, ok := t.appendRet[callee.Origin()]; ok || t.isStdAppend(c) {
							writesSlice = true
						}
					}
				}
			}
		case *ast.IncDecStmt:
			if ix, ok := ast.Unparen(n.X).(*ast.IndexExpr); ok && isSlice(ix.X) {
				writesSlice = true
			}
			if touchesInlineArray(t, n.X) {
				writesArray = true
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				if isSlice(a) {
					writesSlice = true
				}
				// A slice view of an inline array can see a write through
				// an in-out pointer, including an implicit &a receiver.
				if ty := t.typeOf(a); ty != nil {
					if ptr, ok := ty.Underlying().(*types.Pointer); ok && holdsInlineArray(ptr.Elem()) {
						writesArray = true
					}
				}
				// A place (issue #85) that can hold a slice.
				if b, _, ok := f.borrowOf(n, a); ok {
					if mayShare(t.typeOf(b.place)) {
						writesSlice = true
					}
					if touchesInlineArray(t, b.place) {
						writesArray = true
					}
				}
			}
			if op := t.stateWrite(n); op != nil && op.typ == "Buffer" && !bufferReads[op.method] {
				writesSlice = true // a write can change the bytes that b.Bytes() shows (a read does not)
			}
		}
		return true
	})
	return writesSlice, writesArray
}

// touchesInlineArray tells if assigning through the place can change
// storage that an array view sees, including an element of an array.
func touchesInlineArray(t *translator, e ast.Expr) bool {
	if holdsInlineArray(t.typeOf(e)) {
		return true
	}
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.IndexExpr:
			switch u := t.typeOf(x.X).Underlying().(type) {
			case *types.Array:
				return true
			case *types.Pointer:
				if _, ok := u.Elem().Underlying().(*types.Array); ok {
					return true
				}
			}
			e = x.X
		case *ast.SelectorExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return false
		}
	}
}

// holdsInlineArray tells whether a value can hold the backing storage of
// an array view. Fields reached through references are not inline.
func holdsInlineArray(ty types.Type) bool {
	if ty == nil {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return true
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsInlineArray(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// consumedView tells whether the slice expression se, in a function that
// writes a slice, is used at once and not kept, so that its copy in the
// model is the same as the memory that Go shares: a[i:j][k] (an element),
// len(a[i:j]), string(a[i:j]), and an argument of a function of the
// package or of a model of the standard library that only reads it and
// whose results do not share its memory. A write between the slice
// expression and its use cannot happen: the use is in the same expression,
// and a call that writes another argument that overlaps it is an error of
// checkOverlap. A use of an alias b := a[i:j] (rewriteAliases) is such a
// slice expression.
func (f *funcCtx) consumedView(se *ast.SliceExpr) bool {
	t := f.t
	if se.Slice3 {
		return false
	}
	switch t.typeOf(se.X).Underlying().(type) {
	case *types.Slice:
	case *types.Array:
		// A part of a named array that is held by value (issue #398), such as
		// uuid[:4] or string(buf[:]). No other slice of the array exists in
		// this function: a slice expression of an array that is not consumed or
		// written as a borrow is rejected here, and a slice of an array cannot
		// come from the caller (arrays are values). A write cannot happen
		// between the slice expression and its use, and the call that uses it
		// writes no part of the same array (see arrayReadClash).
		if why := f.arrayPartPlace(se.X); why != "" {
			return false
		}
		if call, ok := f.parentOf(se).(*ast.CallExpr); ok && f.arrayReadClash(call, se) {
			return false
		}
	default:
		return false
	}
	for _, e := range []ast.Expr{se.X, se.Low, se.High} {
		if e != nil && hasCall(t.info, e) {
			return false
		}
	}
	switch p := f.parentOf(se).(type) {
	case *ast.IndexExpr:
		return ast.Unparen(p.X) == se
	case *ast.CallExpr:
		if t.isBuiltinAppend(p) && p.Ellipsis.IsValid() && len(p.Args) == 2 && ast.Unparen(p.Args[1]) == se {
			// append(a, b[i:j]...) copies the elements of the part
			// (issue #94).
			return true
		}
		if ast.Unparen(p.Fun) == se || p.Ellipsis.IsValid() {
			return false
		}
		if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() {
			return isString(tv.Type) // string(a[i:j]) copies the bytes
		}
		if id, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				if b.Name() == "copy" && len(p.Args) == 2 && ast.Unparen(p.Args[1]) == se {
					_, array := t.typeOf(se.X).Underlying().(*types.Array)
					root := f.rootVar(se.X)
					// The array check above excludes a destination rooted
					// in the same array. Copy reads the source synchronously.
					return array && root != nil && !isGlobalVar(root)
				}
				return b.Name() == "len"
			}
		}
		if t.calledFunc(p) == nil {
			return false
		}
		if _, ok := t.aliasCall(p); ok {
			return false
		}
		for r := 0; r < max(t.resultCount(p), 1); r++ {
			args, set := t.sharedArgs(p, r)
			for j, a := range args {
				if ast.Unparen(a) == se && set[j] {
					return false
				}
			}
		}
		return true
	}
	return false
}

// rewriteAliases rewrites the aliases to a known place in each function of
// the package (see above). It runs before the analyses of the package, so
// that they see the places.
func (t *translator) rewriteAliases() {
	funcs := t.funcDecls()
	// The in-out parameters tell which calls write: of the body before the
	// rewrite. A write through an alias in a callee is found in the second
	// pass, and run computes them again on the rewritten bodies.
	for pass := 0; pass < 2; pass++ {
		t.findInOut(funcs)
		for _, fd := range funcs {
			for t.rewriteOneAlias(fd) {
			}
		}
	}
	t.inout = nil
	t.shared = nil
}

// newAliasCtx makes the context of a function for the checks of
// rewriteAliases: the parameters and the facts.
func (t *translator) newAliasCtx(fd *ast.FuncDecl) *funcCtx {
	obj := t.info.Defs[fd.Name].(*types.Func)
	f := &funcCtx{
		t:          t,
		fd:         fd,
		sig:        obj.Type().(*types.Signature),
		names:      map[types.Object]string{},
		usedNames:  map[string]bool{},
		mut:        map[types.Object]bool{},
		paramNames: map[types.Object]string{},
	}
	for _, p := range allParams(f.sig) {
		f.paramNames[p] = p.Name()
	}
	return f
}

// rewriteOneAlias rewrites the first alias of fd that it can rewrite, and
// tells whether it did.
func (t *translator) rewriteOneAlias(fd *ast.FuncDecl) bool {
	if t.shared != nil {
		delete(t.shared, fd)
	}
	f := t.newAliasCtx(fd)
	if f.facts().gotos {
		return false
	}
	var cands []*alias
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE && len(n.Lhs) == 1 && len(n.Rhs) == 1 {
				if a := f.aliasOf(n, n.Lhs[0], n.Rhs[0]); a != nil {
					cands = append(cands, a)
				}
			}
		case *ast.DeclStmt:
			g, ok := n.Decl.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR || len(g.Specs) != 1 {
				return true
			}
			vs := g.Specs[0].(*ast.ValueSpec)
			if len(vs.Names) == 1 && len(vs.Values) == 1 {
				if a := f.aliasOf(n, vs.Names[0], vs.Values[0]); a != nil {
					cands = append(cands, a)
				}
			}
		}
		return true
	})
	if len(cands) == 0 {
		return false
	}
	writes := f.writesPointer()
	writesSlice, _ := f.writesSliceOrArrayMem()
	for _, a := range cands {
		switch a.kind {
		case aliasPtr:
			// A copy of a pointer that the checks accept: a function
			// that does not write through a pointer, or a move.
			if !writes || f.freshAt(a.value, a.def) {
				continue
			}
		case aliasPart:
			if !writesSlice {
				continue
			}
		}
		if rule := f.aliasRejected(a, cands); rule != "" {
			if t.aliasRule == nil {
				t.aliasRule = map[*types.Var]string{}
			}
			t.aliasRule[a.v] = rule
			continue
		}
		if f.rewriteAlias(a) {
			delete(t.aliasRule, a.v)
			return true
		}
	}
	return false
}

// aliasOf gives the alias that the declaration def of the local id with
// the value e makes, or nil if it is not an alias of a known place.
func (f *funcCtx) aliasOf(def ast.Stmt, lhs ast.Expr, e ast.Expr) *alias {
	t := f.t
	id, ok := lhs.(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil
	}
	v, ok := t.info.Defs[id].(*types.Var)
	if !ok {
		return nil
	}
	a := &alias{v: v, id: id, def: def, value: ast.Unparen(e)}
	switch x := a.value.(type) {
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return nil
		}
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
			return nil
		}
		a.kind, a.place = aliasAddr, ast.Unparen(x.X)
	case *ast.SliceExpr:
		if x.Slice3 {
			return nil
		}
		if _, ok := t.typeOf(x.X).Underlying().(*types.Slice); !ok {
			return nil
		}
		a.kind, a.place = aliasPart, x
	default:
		if !t.isPointerExpr(x) {
			return nil
		}
		a.kind, a.place = aliasPtr, x
	}
	if !f.aliasPath(a, a.place, true) {
		return nil
	}
	return a
}

// aliasPath checks the path of the place e of a and finds its indexes and
// bounds that are not constants. top is true for the place itself.
func (f *funcCtx) aliasPath(a *alias, e ast.Expr, top bool) bool {
	t := f.t
	index := func(i ast.Expr) bool {
		if i == nil {
			return true
		}
		if hasCall(t.info, i) {
			return false
		}
		if tv := t.info.Types[i]; tv.Value == nil {
			a.frozen = append(a.frozen, i)
		}
		return true
	}
	switch x := e.(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		return ok && !isGlobalVar(v) && (f.isLocalVar(v) || f.isParamVar(v))
	case *ast.ParenExpr:
		return false
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
			return false
		}
		return f.aliasPath(a, x.X, false)
	case *ast.StarExpr:
		return f.aliasPath(a, x.X, false)
	case *ast.IndexExpr:
		switch t.typeOf(x.X).Underlying().(type) {
		case *types.Slice:
		case *types.Map:
			// An entry of a map is not a place (&m[k] is not Go); a
			// pointer in one is.
			if a.kind == aliasAddr && top {
				return false
			}
		default:
			return false
		}
		return f.aliasPath(a, x.X, false) && index(x.Index)
	case *ast.SliceExpr:
		if !top {
			return false
		}
		return f.aliasPath(a, x.X, false) && index(x.Low) && index(x.High)
	}
	return false
}

// aliasSteps gives the root of the place e and its steps: ".f" for a
// field, "*" for the value behind a pointer (also in p.f with a pointer
// p), and "[]" for an element, an entry or a part (any two may be the same
// memory). ok is false if e is not a place.
func (t *translator) aliasSteps(e ast.Expr) (root types.Object, steps []string, ok bool) {
	var rev []string
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			o := t.info.Uses[x]
			if o == nil {
				o = t.info.Defs[x]
			}
			for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
				rev[i], rev[j] = rev[j], rev[i]
			}
			return o, rev, o != nil
		case *ast.SelectorExpr:
			sel, ok := t.info.Selections[x]
			if !ok || sel.Kind() != types.FieldVal {
				return nil, nil, false
			}
			rev = append(rev, "."+x.Sel.Name)
			if t.isPointer(x.X) {
				rev = append(rev, "*")
			}
			e = x.X
		case *ast.StarExpr:
			rev = append(rev, "*")
			e = x.X
		case *ast.IndexExpr:
			rev = append(rev, "[]")
			e = x.X
		case *ast.SliceExpr:
			rev = append(rev, "[]")
			e = x.X
		default:
			return nil, nil, false
		}
	}
}

// dependsOn gives the prefixes of the place of a that its memory depends
// on: the prefix before each "*" and "[]" step, and for n := l.head the
// place itself (n is the value at it).
func (f *funcCtx) dependsOn(a *alias) (types.Object, [][]string) {
	root, steps, ok := f.t.aliasSteps(a.place)
	if !ok {
		return nil, nil
	}
	var out [][]string
	for i, s := range steps {
		if s == "*" || s == "[]" {
			out = append(out, steps[:i])
		}
	}
	if a.kind == aliasPtr {
		out = append(out, steps)
	}
	return root, out
}

// aliasWrite is a statement that can change the memory of a place: the
// place that it writes, as a root and steps. A write of the place writes
// all the memory in it.
type aliasWrite struct {
	at    ast.Node
	root  types.Object
	steps []string
	addr  bool // &place: the pointer can write the place later
}

// writesOf gives the writes in the body of the function, other than in the
// statement skip.
func (f *funcCtx) writesOf(skip ast.Node) []aliasWrite {
	t := f.t
	var out []aliasWrite
	add := func(at ast.Node, e ast.Expr, extra string) {
		e = ast.Unparen(e)
		if id, ok := e.(*ast.Ident); ok && (id.Name == "_" || t.info.Defs[id] != nil) {
			return // a new variable
		}
		root, steps, ok := t.aliasSteps(e)
		if !ok {
			// A place that the check cannot follow: it writes all.
			root, steps = nil, nil
		}
		if extra != "" {
			steps = append(append([]string{}, steps...), extra)
		}
		out = append(out, aliasWrite{at: at, root: root, steps: steps})
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if n == nil || n == skip {
			return n != skip
		}
		at := f.stmtOf(n)
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				add(n, l, "")
			}
		case *ast.IncDecStmt:
			add(n, n.X, "")
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if e != nil {
						add(n, e, "")
					}
				}
			}
		case *ast.UnaryExpr:
			// &x: the address of a place lets other code write it.
			if n.Op == token.AND {
				if _, ok := ast.Unparen(n.X).(*ast.CompositeLit); !ok {
					add(at, n.X, "")
					out[len(out)-1].addr = true
				}
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				a = ast.Unparen(a)
				switch {
				case isAddr(a):
					add(at, a.(*ast.UnaryExpr).X, "")
				case t.isPointer(a):
					add(at, a, "*")
				case t.isSliceOrMap(a):
					add(at, a, "[]")
				default:
					add(at, a, "")
				}
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "delete", "clear", "copy":
						add(at, n.Args[0], "[]")
					}
				}
			}
		}
		return true
	})
	return out
}

func isAddr(e ast.Expr) bool {
	u, ok := ast.Unparen(e).(*ast.UnaryExpr)
	return ok && u.Op == token.AND
}

// prefixOf tells whether the steps w are a prefix of the steps d, or the
// same.
func prefixOf(w, d []string) bool {
	if len(w) > len(d) {
		return false
	}
	for i := range w {
		if w[i] != d[i] {
			return false
		}
	}
	return true
}

// aliasRejected tells why rewriteAliases does not rewrite a: the rule of
// shared memory that would accept it, or "" if it can rewrite it. cands are
// the aliases of the function that are not rewritten yet: a write through
// one of them can be a write of any place, until it is rewritten.
func (f *funcCtx) aliasRejected(a *alias, cands []*alias) string {
	s := f.facts()
	// The alias is set only in its declaration.
	if len(s.sources[a.v]) != 1 || s.odd[a.v] {
		if f.walks(a.v) {
			return RuleListWalk
		}
		return RuleHeap // the place is not the same on all paths
	}
	// The name must be its own: the rewritten uses keep the name of the
	// alias, and the checks compare places as text.
	if f.nameShared(a.v) {
		return RuleAlias
	}
	uses := s.uses[a.v]
	for _, u := range uses {
		if s.inLit[u] || s.setOnly[u] {
			return RuleHeap
		}
		if f.inDeferOrGo(u) {
			return RuleHeap
		}
		if rule := f.aliasUseRule(a, u); rule != "" {
			return rule
		}
	}
	// The memory of the place must not change while the alias lives.
	root, deps := f.dependsOn(a)
	if root == nil {
		return RuleAlias
	}
	other := map[types.Object]bool{}
	for _, c := range cands {
		if c != a {
			other[c.v] = true
		}
	}
	for _, w := range f.writesOf(a.def) {
		breaks := w.root == nil || other[w.root]
		if !breaks && w.root == root {
			for _, d := range deps {
				if prefixOf(w.steps, d) {
					breaks = true
				}
			}
		}
		if !breaks {
			continue
		}
		if w.addr {
			// &l: code after it can write l through the pointer, also
			// when the & is before the alias.
			return RuleHeap
		}
		if !f.runsAfter(a.v, a.def, w.at) {
			continue
		}
		if f.liveAfter(a.v, w.at) {
			return RuleHeap
		}
		for _, u := range uses {
			if in(w.at, u) && !f.readBeforeAppend(w.at, u) {
				return RuleHeap
			}
		}
	}
	return ""
}

// spreadOfAppend tells whether u is b in the call append(r, b...).
func (f *funcCtx) spreadOfAppend(call *ast.CallExpr, u ast.Expr) bool {
	return f.t.isBuiltinAppend(call) && call.Ellipsis.IsValid() && len(call.Args) == 2 && ast.Unparen(call.Args[1]) == u
}

// readBeforeAppend tells whether the use u of an alias in the statement at
// is b in r = append(r, b...): Go reads the elements of b before the
// append writes r (issue #94).
func (f *funcCtx) readBeforeAppend(at ast.Node, u *ast.Ident) bool {
	as, ok := at.(*ast.AssignStmt)
	if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	call, ok := ast.Unparen(as.Rhs[0]).(*ast.CallExpr)
	return ok && f.spreadOfAppend(call, u) && types.ExprString(as.Lhs[0]) == types.ExprString(call.Args[0])
}

// nameShared tells whether another variable of the function has the name
// of v.
func (f *funcCtx) nameShared(v *types.Var) bool {
	shared := false
	for _, p := range allParams(f.sig) {
		if p.Name() == v.Name() {
			shared = true
		}
	}
	ast.Inspect(f.fd, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id.Name == v.Name() {
			if o := f.t.info.Defs[id]; o != nil && o != types.Object(v) {
				shared = true
			}
		}
		return !shared
	})
	if res := f.sig.Results(); res != nil {
		for i := 0; i < res.Len(); i++ {
			if res.At(i).Name() == v.Name() {
				shared = true
			}
		}
	}
	return shared
}

// inDeferOrGo tells whether n is in a defer or a go statement.
func (f *funcCtx) inDeferOrGo(n ast.Node) bool {
	for p := f.facts().parent[n]; p != nil; p = f.facts().parent[p] {
		switch p.(type) {
		case *ast.DeferStmt, *ast.GoStmt:
			return true
		}
	}
	return false
}

// aliasUseRule gives "" if the use u of the alias a is one that the
// rewrite keeps the same, else the rule for it: the use reads or writes
// through the alias, compares a pointer with nil, or is an argument of a
// call. A return, a copy or a store would be a second name for the place.
func (f *funcCtx) aliasUseRule(a *alias, u *ast.Ident) string {
	t := f.t
	s := f.facts()
	if _, ok := s.parent[u].(*ast.ParenExpr); ok {
		return RuleAlias
	}
	switch p := s.parent[u].(type) {
	case *ast.SelectorExpr:
		if p.X == u && a.kind != aliasPart {
			return ""
		}
	case *ast.StarExpr:
		if a.kind != aliasPart {
			return ""
		}
	case *ast.IndexExpr:
		if p.X == u && a.kind == aliasPart {
			return ""
		}
	case *ast.BinaryExpr:
		if a.kind == aliasPtr && (p.Op == token.EQL || p.Op == token.NEQ) &&
			(isNil(t.info, p.X) || isNil(t.info, p.Y)) {
			return ""
		}
	case *ast.CallExpr:
		if a.kind == aliasPart && f.spreadOfAppend(p, u) {
			// append(r, b...) copies the elements of the part (issue
			// #94).
			return ""
		}
		if ast.Unparen(p.Fun) == u || p.Ellipsis.IsValid() {
			return RuleAlias
		}
		if id, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				if b.Name() == "len" && a.kind == aliasPart {
					return ""
				}
				return RuleAlias // append, copy, cap
			}
		}
		if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() {
			return RuleAlias // a conversion
		}
		if t.calledFunc(p) == nil && t.stateWrite(p) == nil {
			return RuleAlias // a function value: it can keep the place
		}
		return ""
	case *ast.ReturnStmt:
		return f.ruleOfReturned(f.rootVar(a.place))
	case *ast.AssignStmt, *ast.ValueSpec, *ast.CompositeLit, *ast.KeyValueExpr:
		return RuleHeap // a second name that lives on
	}
	return RuleAlias
}

// rewriteAlias rewrites the alias a in the body: the declaration and each
// use. It is false if the declaration is where the rewrite cannot put the
// statements that it needs.
func (f *funcCtx) rewriteAlias(a *alias) bool {
	t := f.t
	s := f.facts()
	pkg := t.pkg
	// The new locals for the indexes and bounds, with their values now.
	frozen := map[ast.Expr]*types.Var{}
	var lhs []ast.Expr
	var rhs []ast.Expr
	names := []string{"lo", "hi"}
	for k, e := range a.frozen {
		name := a.v.Name() + "_i"
		if a.kind == aliasPart && len(a.frozen) <= 2 {
			name = a.v.Name() + "_" + names[k]
		} else if len(a.frozen) > 1 {
			name = a.v.Name() + "_i" + string(rune('0'+k))
		}
		ty := t.info.Types[e].Type
		if b, ok := ty.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
			ty = types.Default(ty)
		}
		v := types.NewVar(a.def.Pos(), pkg, name, ty)
		frozen[e] = v
		id := &ast.Ident{Name: name, NamePos: a.def.Pos()}
		t.info.Defs[id] = v
		lhs = append(lhs, id)
		rhs = append(rhs, e)
	}
	var stmts []ast.Stmt
	if len(lhs) > 0 {
		stmts = append(stmts, &ast.AssignStmt{Lhs: lhs, TokPos: a.def.Pos(), Tok: token.DEFINE, Rhs: rhs})
	}
	// A read of the place, so that the program panics where Go panics: an
	// index or a bound out of range, or a nil pointer on the path.
	if t.mayPanicPlace(a.place) {
		blank := &ast.Ident{Name: "_", NamePos: a.def.Pos()}
		chk := &ast.AssignStmt{Lhs: []ast.Expr{blank}, TokPos: a.def.Pos(), Tok: token.ASSIGN,
			Rhs: []ast.Expr{t.clonePlace(a.place, a.id, frozen)}}
		if t.aliasChecks == nil {
			t.aliasChecks = map[ast.Stmt]bool{}
		}
		t.aliasChecks[chk] = true
		stmts = append(stmts, chk)
	}
	if !f.replaceStmt(s.parent[a.def], a.def, stmts) {
		return false
	}
	if t.aliasPlace == nil {
		t.aliasPlace = map[types.Object]string{}
	}
	t.aliasPlace[a.v] = types.ExprString(a.value)
	for _, u := range s.uses[a.v] {
		p := s.parent[u]
		r := t.clonePlace(a.place, u, frozen)
		switch {
		case a.kind != aliasAddr:
			replaceExpr(p, u, r)
		case isStar(p):
			// *p is the place.
			replaceExpr(s.parent[p], p.(ast.Expr), r)
		case isSelX(p, u):
			// p.f is x.f; Go takes the address of x for a method with a
			// pointer receiver.
			replaceExpr(p, u, r)
		default:
			addr := &ast.UnaryExpr{OpPos: u.Pos(), Op: token.AND, X: r}
			t.info.Types[addr] = t.info.Types[a.value]
			replaceExpr(p, u, addr)
		}
	}
	return true
}

func isStar(n ast.Node) bool {
	_, ok := n.(*ast.StarExpr)
	return ok
}

func isSelX(n ast.Node, x ast.Expr) bool {
	sel, ok := n.(*ast.SelectorExpr)
	return ok && sel.X == x
}

// mayPanicPlace tells whether reading the place e can panic: an index, a
// part of a slice, or a step through a pointer.
func (t *translator) mayPanicPlace(e ast.Expr) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if t.isPointer(x.X) {
				return true
			}
			e = x.X
		case *ast.IndexExpr:
			if !isMap(t.typeOf(x.X)) {
				return true
			}
			e = x.X
		case *ast.SliceExpr, *ast.StarExpr:
			return true
		default:
			return false
		}
	}
}

// clonePlace makes a copy of the place e for the use u of an alias, with
// the new locals frozen for its indexes and bounds, and with the types of
// e. Its nodes are in the text of u (from u.Pos() to u.End()), so that the
// checks of liveness see the place where the alias is used. Its root has
// the name of u: the checks find the variable by its object, not its name.
func (t *translator) clonePlace(e ast.Expr, u *ast.Ident, frozen map[ast.Expr]*types.Var) ast.Expr {
	end := u.End()
	var clone func(e ast.Expr) ast.Expr
	clone = func(e ast.Expr) ast.Expr {
		if v, ok := frozen[e]; ok {
			id := &ast.Ident{Name: v.Name(), NamePos: u.Pos()}
			t.info.Uses[id] = v
			tv := t.info.Types[e]
			tv.Type = v.Type()
			tv.Value = nil
			t.info.Types[id] = tv
			return id
		}
		tv := t.info.Types[e]
		if tv.Value != nil {
			lit := &ast.BasicLit{ValuePos: u.Pos(), Kind: token.INT, Value: tv.Value.ExactString()}
			t.info.Types[lit] = tv
			return lit
		}
		var out ast.Expr
		switch x := e.(type) {
		case *ast.Ident:
			id := &ast.Ident{Name: u.Name, NamePos: u.Pos()}
			o := t.info.Uses[x]
			if o == nil {
				o = t.info.Defs[x]
			}
			t.info.Uses[id] = o
			out = id
		case *ast.ParenExpr:
			return clone(x.X)
		case *ast.SelectorExpr:
			pos := end - token.Pos(len(x.Sel.Name))
			if pos < u.Pos() {
				pos = u.Pos()
			}
			sel := &ast.Ident{Name: x.Sel.Name, NamePos: pos}
			t.info.Uses[sel] = t.info.Uses[x.Sel]
			c := &ast.SelectorExpr{X: clone(x.X), Sel: sel}
			if s, ok := t.info.Selections[x]; ok {
				t.info.Selections[c] = s
			}
			out = c
		case *ast.StarExpr:
			out = &ast.StarExpr{Star: u.Pos(), X: clone(x.X)}
		case *ast.IndexExpr:
			out = &ast.IndexExpr{X: clone(x.X), Lbrack: end - 1, Index: clone(x.Index), Rbrack: end - 1}
		case *ast.SliceExpr:
			c := &ast.SliceExpr{X: clone(x.X), Lbrack: end - 1, Rbrack: end - 1}
			if x.Low != nil {
				c.Low = clone(x.Low)
			}
			if x.High != nil {
				c.High = clone(x.High)
			}
			out = c
		default:
			// aliasPath accepts only the forms above, and indexes are
			// frozen or constants.
			panic("clonePlace: " + types.ExprString(e))
		}
		t.info.Types[out] = tv
		return out
	}
	return clone(e)
}

// replaceStmt replaces the statement old in its parent with the statements
// news. It is false if the parent cannot hold them (the init statement of
// an if statement holds one).
func (f *funcCtx) replaceStmt(parent ast.Node, old ast.Stmt, news []ast.Stmt) bool {
	splice := func(list []ast.Stmt) ([]ast.Stmt, bool) {
		for i, s := range list {
			if s == old {
				out := append([]ast.Stmt{}, list[:i]...)
				out = append(out, news...)
				return append(out, list[i+1:]...), true
			}
		}
		return list, false
	}
	var one ast.Stmt
	switch len(news) {
	case 0:
	case 1:
		one = news[0]
	}
	var ok bool
	switch p := parent.(type) {
	case *ast.BlockStmt:
		p.List, ok = splice(p.List)
		return ok
	case *ast.CaseClause:
		p.Body, ok = splice(p.Body)
		return ok
	case *ast.CommClause:
		p.Body, ok = splice(p.Body)
		return ok
	}
	if len(news) > 1 {
		return false
	}
	switch p := parent.(type) {
	case *ast.IfStmt:
		if p.Init == old {
			p.Init = one
			return true
		}
	case *ast.SwitchStmt:
		if p.Init == old {
			p.Init = one
			return true
		}
	case *ast.TypeSwitchStmt:
		if p.Init == old {
			p.Init = one
			return true
		}
	case *ast.ForStmt:
		if p.Init == old {
			p.Init = one
			return true
		}
	}
	return false
}

var exprType = reflect.TypeOf((*ast.Expr)(nil)).Elem()

// replaceExpr replaces the child old of the node parent with new.
func replaceExpr(parent ast.Node, old, new ast.Expr) {
	v := reflect.ValueOf(parent).Elem()
	for i := 0; i < v.NumField(); i++ {
		fld := v.Field(i)
		switch {
		case fld.Type() == exprType:
			if !fld.IsNil() && fld.Interface() == ast.Node(old) {
				fld.Set(reflect.ValueOf(new))
				return
			}
		case fld.Kind() == reflect.Slice && fld.Type().Elem() == exprType:
			for j := 0; j < fld.Len(); j++ {
				if el := fld.Index(j); !el.IsNil() && el.Interface() == ast.Node(old) {
					el.Set(reflect.ValueOf(new))
					return
				}
			}
		}
	}
	panic("replaceExpr: no child " + types.ExprString(old))
}

// arrayReadClash tells whether call writes an argument that is a part of the
// same variable as the array of se (a read part of an array that the call also
// writes: the model gives a copy of the array to the read, which would not see
// the write). The check is by the root variable, so it is conservative.
func (f *funcCtx) arrayReadClash(call *ast.CallExpr, se *ast.SliceExpr) bool {
	root := f.rootVar(se.X)
	if root == nil {
		return true
	}
	for _, a := range f.t.inoutArgs(call) {
		if f.rootVar(a) == root {
			return true
		}
	}
	return false
}
