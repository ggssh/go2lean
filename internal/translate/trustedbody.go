package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// What a //lean:trusted body does to the memory of its parameters
// (issue #892).
//
// go2lean does not translate the body of a //lean:trusted function, so no
// rule of the translator rejects the Go code in it that the analyses do not
// follow: a write in a call of a function literal, through reflect, in a
// clear, through a pointer in a slice. findInOut looks for writes and
// misses these, and the model then said that the argument is the same after the
// call. So for a trusted body the question is the other way around: a
// parameter is written unless each use of it is one that is known only to
// read (paramUses). Else the function gives its final value back, as each
// function that writes a parameter does (findInOut), and only its contract
// says what the value is.
//
// The functions that a trusted body calls may have no translation either,
// so paramUses reads the body of each function of the program in this way.

// memUse is what a function can do with the memory of a parameter.
type memUse uint8

const (
	usedWrite   memUse = 1 << iota // it can write it, or keep it
	usedResult                     // a result can share it
	usedCalls                      // the library can call a method of it (libraryCalls)
	usedDynamic                    // as dynamicUse says, if each value in an interface of the package has a type of the package
	usedAppend                     // it can append to the slice: a write past its end, which a longer slice of the caller sees
	// The same as usedWrite and usedResult, for memory that the function gets
	// in a value that the caller cannot follow either (opaque). The
	// translated code has a model of these values with no memory, but another
	// trusted body can put a slice in one.
	opaqueWrite
	opaqueResult
)

// opaqueUse gives use for memory in an opaque value.
func opaqueUse(use memUse) memUse {
	out := use &^ (usedWrite | usedResult | usedAppend)
	if use&usedWrite != 0 {
		out |= opaqueWrite
	}
	if use&usedResult != 0 {
		out |= opaqueResult
	}
	return out
}

// flowState is what use knows of the value of an expression.
type flowState struct {
	shared bool // the place is in the memory, and not only in the variable
	direct bool // the value is a part of the parameter, with the type that it has there
	opaque bool // the memory comes from an opaque part of the parameter
	whole  bool // the memory can be the memory of the parameter itself, and not of an element or a field
}

// flowTo is called for each local variable that takes a value.
type flowTo func(v *types.Var, st flowState)

// bodyFlow follows the values in the body of a function.
type bodyFlow struct {
	t      *translator
	fd     *ast.FuncDecl
	parent map[ast.Node]ast.Node
	uses   map[*types.Var][]*ast.Ident
	// results are the named results, which a return with no value gives.
	results map[*types.Var]bool
}

func (t *translator) newBodyFlow(fd *ast.FuncDecl) *bodyFlow {
	b := &bodyFlow{t: t, fd: fd, parent: map[ast.Node]ast.Node{}, uses: map[*types.Var][]*ast.Ident{}, results: map[*types.Var]bool{}}
	var stack []ast.Node
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			b.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok {
				b.uses[v] = append(b.uses[v], id)
			}
		}
		return true
	})
	res := t.funcObj(fd).Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		b.results[res.At(i)] = true
	}
	return b
}

// findParamUses computes paramUses: for each function of the package and
// each parameter (the receiver is 0), what it can do with its memory. It is
// the least fixed point over the calls.
func (t *translator) findParamUses() {
	t.paramUses = map[*types.Func][]memUse{}
	var flows []*bodyFlow
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body != nil {
			flows = append(flows, t.newBodyFlow(fd))
			t.paramUses[fn] = make([]memUse, len(allParams(fn.Type().(*types.Signature))))
		}
	})
	for changed := true; changed; {
		changed = false
		for _, b := range flows {
			fn := t.funcObj(b.fd)
			for i, p := range allParams(fn.Type().(*types.Signature)) {
				if use := b.param(p); use != t.paramUses[fn][i] {
					t.paramUses[fn][i], changed = use, true
				}
			}
		}
	}
}

// hasTrusted tells if the package has a function with //lean:trusted.
func (t *translator) hasTrusted() (found bool) {
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		found = found || docHas(fd.Doc, "//lean:trusted")
	})
	return found
}

// checkTrustedWrites rejects a trusted function that can write memory in a
// parameter that is not a slice, a map or a pointer: the function gives back
// only the final value of one of those.
func (f *funcCtx) checkTrustedWrites() {
	t := f.t
	fn := t.funcObj(f.fd)
	for i, p := range allParams(f.sig) {
		use := t.paramUses[fn][i]
		if where := t.carries(f.sig, p); where != "" && use&(usedWrite|usedResult) != 0 {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can put the memory of its parameter " + p.Name() + " in " + where
			t.unsupportedFix(f.fd, what,
				what+": the model of an error, a function or an interface of the standard library has no memory, so it does not see that another function writes the parameter through it (issue #909)",
				"Copy the parameter in the code that calls the function, or do not give this value back.")
			return
		}
		if _, ok := p.Type().Underlying().(*types.Slice); ok && use&usedAppend != 0 {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can append to its parameter " + p.Name()
			t.unsupportedFix(f.fd, what,
				what+": the append can write after the end of the slice, in memory that a longer slice of the caller has (issue #892)",
				"Append to a copy (append([]T(nil), "+p.Name()+"...)), or give the function a pointer to the slice.")
			return
		}
		if use&usedWrite == 0 || slices.Contains(t.inout[fn], i) {
			continue
		}
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory in its parameter " + p.Name() + " of type " + types.TypeString(p.Type(), t.qualifier)
		t.unsupportedFix(f.fd, what,
			what+": go2lean does not know that each use of the parameter in the body only reads it, and the model gives back the final value only of a slice, a map or a pointer (issue #892)",
			"Give the function the slice, the map or a pointer, or the parts that it needs (numbers and strings).")
		return
	}
}

// carries tells where a function with the signature sig can give the memory of
// its parameter p back in a value whose model has no memory: "its result", or
// another parameter that it can write. It is "" if there is no such place.
func (t *translator) carries(sig *types.Signature, p *types.Var) string {
	for i := 0; i < sig.Results().Len(); i++ {
		if t.hides(sig.Results().At(i).Type(), p.Type()) {
			return "its result"
		}
	}
	for _, q := range allParams(sig) {
		switch q.Type().Underlying().(type) {
		case *types.Slice, *types.Map, *types.Pointer:
			if q != p && holdsVisible(q.Type()) && t.hides(q.Type(), p.Type()) {
				return "its parameter " + q.Name()
			}
		}
	}
	return ""
}

// hides tells if a value of type ty can have an opaque value that holds
// memory of a value of the type param.
func (t *translator) hides(ty, param types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		switch _, isFunc := ty.Underlying().(*types.Signature); {
		case isError(ty):
			found = found || t.errorHolds(param)
		case isFunc, types.IsInterface(ty) && opaque(ty):
			found = true
		}
	})
	return found
}

// errorHolds tells if an error can hold memory of a value of the type param:
// the program has a type of an error with memory in it, or the value can
// have an error or a pointer that is one.
func (t *translator) errorHolds(param types.Type) (found bool) {
	isErr := func(ty types.Type) bool {
		m, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, t.pkg, "Error")
		return m != nil
	}
	typesIn(param, func(ty types.Type) {
		found = found || isTypeParam(ty) || types.IsInterface(ty) && !opaque(ty) || !types.IsInterface(ty) && isErr(ty)
	})
	if found {
		return true
	}
	check := func(o types.Object) {
		tn, ok := o.(*types.TypeName)
		if !ok || types.IsInterface(tn.Type()) || isTypeParam(tn.Type()) {
			return
		}
		if ty := types.Unalias(tn.Type()); isErr(ty) {
			found = found || !opaque(ty)
		}
	}
	for _, o := range t.info.Defs {
		check(o)
	}
	for _, p := range t.programImports() {
		for _, n := range p.Scope().Names() {
			check(p.Scope().Lookup(n))
		}
	}
	return found
}

// paramUse gives what the function fn does with the memory of its argument
// j (the receiver is 0).
func (t *translator) paramUse(fn *types.Func, j int) memUse {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if n := len(allParams(sig)); sig.Variadic() && j >= n {
		j = n - 1
	}
	uses := t.paramUses[fn]
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		if s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]; s != nil {
			uses = s.uses
		}
	}
	if j >= len(uses) {
		return usedWrite | usedResult // not known: it has no body
	}
	return uses[j]
}

// param gives what the body does with the memory of the parameter p: with p,
// and with each local variable that can take a value from its memory.
func (b *bodyFlow) param(p *types.Var) (use memUse) {
	if !holdsVisible(p.Type()) {
		return 0
	}
	for _, id := range b.uses[p] {
		use |= b.memory(id, flowState{direct: true, whole: true})
	}
	return use
}

// memory gives what the body does with the memory of e, a use of a parameter
// or another expression: with e, and with each local variable that can take
// a value from it.
func (b *bodyFlow) memory(e ast.Expr, st flowState) (use memUse) {
	type local struct {
		v  *types.Var
		st flowState
	}
	seen := map[local]bool{}
	var todo []local
	flow := func(v *types.Var, st flowState) {
		st.shared = false
		if l := (local{v, st}); !seen[l] {
			seen[l] = true
			todo = append(todo, l)
		}
	}
	use = b.use(e, st, flow)
	for len(todo) > 0 {
		l := todo[0]
		todo = todo[1:]
		if b.results[l.v] {
			if l.st.opaque {
				use |= opaqueResult
			} else {
				use |= usedResult
			}
		}
		for _, id := range b.uses[l.v] {
			use |= b.use(id, l.st, flow)
		}
	}
	return use
}

// holdsVisible tells if a value of type ty can hold memory that a caller
// sees: a slice, a map or a pointer, also as an integer (uintptr) or in a
// struct, an array or an interface. An address of the heap is not
// one (the heap has the memory: trustedstate.go), and neither is a value of the
// standard library that nothing writes.
func holdsVisible(ty types.Type) bool { return holdsMemoryIn(ty, true) }

// opaque tells if the memory in a value of type ty is only in an error or an
// interface of the standard library. The model of such a value
// has no memory, so the translated code sees no change of it.
func opaque(ty types.Type) bool { return !holdsMemoryIn(ty, false) }

func holdsMemoryIn(ty types.Type, inOpaque bool) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		if ty == nil {
			return true
		}
		ty = types.Unalias(ty)
		if seen[ty] || isHeapPtr(ty) || neverWritten(ty) {
			return false
		}
		seen[ty] = true
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr
		case *types.Signature:
			return false // see callUse and method: what makes a function with the memory is a write
		case *types.Interface:
			n, ok := ty.(*types.Named)
			return inOpaque || !isError(ty) && (!ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()))
		case *types.Array:
			return holds(u.Elem())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if holds(u.Field(i).Type()) {
					return true
				}
			}
			return false
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				if holds(u.At(i).Type()) {
					return true
				}
			}
			return false
		}
		return true
	}
	return holds(ty)
}

// neverWritten: a type of the standard library with pointers whose methods
// write nothing that a program sees.
func neverWritten(ty types.Type) bool {
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
		n, ok := ty.(*types.Named)
		return ok && n.Obj().Pkg() != nil && slices.Contains([]string{"regexp.Regexp", "time.Location", "strings.Replacer", "os.File", "log.Logger"}, n.Obj().Pkg().Path()+"."+n.Obj().Name())
	}
	n, ok := ty.(*types.Named)
	return ok && n.Obj().Pkg() != nil && slices.Contains([]string{"time.Time", "net/netip.Addr", "net/netip.AddrPort", "net/netip.Prefix"}, n.Obj().Pkg().Path()+"."+n.Obj().Name())
}

// use gives what the code does with the memory of the value of e, a use of a
// variable: it goes from e to the expressions around it as long as they can
// hold the memory. It calls flow for each local variable that takes such a
// value. A use that it does not know is a write.
func (b *bodyFlow) use(e ast.Expr, st flowState, flow flowTo) (use memUse) {
	t := b.t
	defer func() {
		if st.opaque {
			use = opaqueUse(use)
		}
	}()
	for {
		up := b.parent[e]
		// The place itself: a part of it, its address, or a write of it.
		switch p := up.(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.SelectorExpr:
			s := t.info.Selections[p]
			if s == nil {
				return usedWrite
			}
			if s.Kind() != types.FieldVal {
				if _, ok := t.typeOf(e).Underlying().(*types.Interface); ok && st.direct && opaque(t.typeOf(e)) {
					st.opaque = true
				}
				return use | b.method(p, e, st, flow)
			}
			if t.isHeapPtrExpr(e) {
				return use // a node of the heap: trustedstate.go
			}
			st.shared = st.shared || s.Indirect()
			e = p
			continue
		case *ast.IndexExpr:
			if p.X != e {
				if holdsVisible(t.typeOf(e)) {
					return usedWrite // a key, which m[k] = v keeps
				}
				return use
			}
			if _, isArray := t.typeOf(e).Underlying().(*types.Array); !isArray {
				st.shared = true
			}
			st.whole = st.whole && !st.direct
			e = p
			continue
		case *ast.StarExpr:
			if t.isHeapPtrExpr(e) {
				return use
			}
			st.shared = true
			e = p
			continue
		case *ast.SliceExpr:
			if p.X != e {
				return use
			}
			if st.whole && t.usesCap(p) {
				use |= usedWrite | usedAppend // the memory after the end
			}
			st.shared = true
			e = p
			continue
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				st.shared = true
				e = p
				continue
			}
		case *ast.IncDecStmt:
			if st.shared {
				return usedWrite
			}
			return use
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				if st.shared {
					return usedWrite
				}
				return use
			}
		case *ast.RangeStmt:
			if p.X != e {
				if st.shared {
					return usedWrite
				}
				return use
			}
		}
		// The value of e.
		if !holdsVisible(t.typeOf(e)) {
			return use
		}
		st.opaque = st.opaque || st.direct && opaque(t.typeOf(e))
		switch p := up.(type) {
		case *ast.AssignStmt:
			return use | b.into(p.Lhs, slices.Index(p.Rhs, e), len(p.Rhs), st, flow)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, id := range p.Names {
				lhs = append(lhs, id)
			}
			return use | b.into(lhs, slices.Index(p.Values, e), len(p.Values), st, flow)
		case *ast.KeyValueExpr:
			lit, ok := b.parent[p].(*ast.CompositeLit)
			if !ok {
				return usedWrite
			}
			e = lit
		case *ast.CompositeLit:
			e = p
		case *ast.TypeAssertExpr:
			if p.Type != nil {
				e = p
				st.direct = false
				continue
			}
			// switch x := e.(type): x has a variable for each case.
			as, ok := b.parent[p].(*ast.AssignStmt)
			if !ok {
				return use
			}
			sw, ok := b.parent[as].(*ast.TypeSwitchStmt)
			if !ok {
				return usedWrite
			}
			for _, cc := range sw.Body.List {
				if v, ok := t.info.Implicits[cc].(*types.Var); ok {
					flow(v, flowState{opaque: st.opaque, whole: st.whole})
				}
			}
			return use
		case *ast.CallExpr:
			u, result := b.arg(p, e, st)
			use |= u
			if !result || use&usedWrite != 0 {
				return use
			}
			e = p
		case *ast.ReturnStmt:
			if b.inLit(p) {
				return usedWrite // the caller of the function literal gets it
			}
			// A deferred function literal can use a named result after this.
			res := t.funcObj(b.fd).Type().(*types.Signature).Results()
			to := flowState{opaque: st.opaque, whole: st.whole}
			if i := slices.Index(p.Results, e); len(p.Results) == res.Len() {
				flow(res.At(i), to)
			} else {
				for i := 0; i < res.Len(); i++ {
					if holdsVisible(res.At(i).Type()) {
						flow(res.At(i), to)
					}
				}
			}
			return use | usedResult
		case *ast.RangeStmt:
			switch t.typeOf(e).Underlying().(type) {
			case *types.Slice, *types.Array, *types.Map, *types.Pointer:
			default:
				return usedWrite
			}
			for _, x := range []ast.Expr{p.Key, p.Value} {
				if x != nil && holdsVisible(t.typeOf(x)) {
					// x has the type of the element, or the assignment converts it.
					use |= b.into([]ast.Expr{x}, 0, 1, flowState{direct: st.direct && p.Tok == token.DEFINE, opaque: st.opaque, whole: st.whole && !st.direct}, flow)
				}
			}
			return use
		case *ast.BinaryExpr:
			e = p // a comparison, or arithmetic with a uintptr
		case *ast.ExprStmt, *ast.CaseClause, *ast.SwitchStmt:
			return use
		default:
			return usedWrite
		}
		st.shared = true
		st.direct = false
	}
}

// into gives the use of the value i of n values, for an assignment to lhs:
// a local variable takes it, or a field of one. Any other place keeps it.
func (b *bodyFlow) into(lhs []ast.Expr, i, n int, st flowState, flow flowTo) (use memUse) {
	t := b.t
	if len(lhs) == n {
		lhs = lhs[i : i+1]
	} else {
		st.direct = false
	}
	for _, l := range lhs {
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" {
			continue
		}
		if !holdsVisible(t.typeOf(l)) {
			continue
		}
		to := st
		for done := false; !done; {
			switch x := ast.Unparen(l).(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[x]; s == nil || s.Indirect() {
					return usedWrite
				}
				l, to.direct = x.X, false
			case *ast.IndexExpr:
				if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
					return usedWrite
				}
				l, to.direct = x.X, false
			case *ast.Ident:
				v, _ := t.info.ObjectOf(x).(*types.Var)
				if v == nil || isGlobalVar(v) {
					return usedWrite
				}
				flow(v, to)
				done = true
			default:
				return usedWrite
			}
		}
	}
	return use
}

// inLit tells if n is in a function literal of the body.
func (b *bodyFlow) inLit(n ast.Node) bool {
	for ; n != nil; n = b.parent[n] {
		if _, ok := n.(*ast.FuncLit); ok {
			return true
		}
	}
	return false
}

// method gives the use of e in the method e.M: sel. A value of the method
// that is not called is a use that is not known.
func (b *bodyFlow) method(sel *ast.SelectorExpr, e ast.Expr, st flowState, flow flowTo) memUse {
	var fun ast.Expr = sel
	for {
		p, ok := b.parent[fun].(*ast.ParenExpr)
		if !ok {
			break
		}
		fun = p
	}
	c, ok := b.parent[fun].(*ast.CallExpr)
	if !ok || c.Fun != fun {
		return usedWrite
	}
	// A method with a pointer receiver on a value gets its address.
	if !holdsVisible(b.t.typeOf(e)) && !st.shared {
		return 0
	}
	use, result := b.callUse(c, e, 0, st)
	if result && use&usedWrite == 0 {
		use |= b.use(c, flowState{shared: true, opaque: st.opaque, whole: st.whole}, flow)
	}
	return use
}

// arg gives the use of e, an argument of the call c, and whether the result
// can hold the memory of e.
func (b *bodyFlow) arg(c *ast.CallExpr, e ast.Expr, st flowState) (use memUse, result bool) {
	t := b.t
	i := slices.Index(c.Args, e)
	if i < 0 {
		return usedWrite, false
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if isUintptr(t.typeOf(e)) && !holdsVisible(tv.Type) {
			return usedWrite, false // the address as another integer
		}
		return 0, true
	}
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch bi.Name() {
			case "len", "cap", "print", "println", "Sizeof", "Alignof", "Offsetof":
				return 0, false
			case "append":
				if i > 0 {
					return 0, !c.Ellipsis.IsValid() || b.elemsHold(e)
				}
				if st.whole {
					return usedWrite | usedAppend, false
				}
			case "copy":
				if i == 1 && !b.elemsHold(e) {
					return 0, false
				}
			}
			return usedWrite, false // also panic: recover gives the value back
		}
	}
	fn := t.callee(c)
	if fn != nil && fn.Type().(*types.Signature).Recv() != nil {
		i++
	}
	return b.callUse(c, e, i, st)
}

// usesCap tells if the slice expression e uses cap: s[:cap(s)].
func (t *translator) usesCap(e *ast.SliceExpr) (found bool) {
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			b, ok := t.info.Uses[id].(*types.Builtin)
			found = found || ok && b.Name() == "cap"
		}
		return true
	})
	return found
}

// paramIndex gives the index of the parameter e of the function.
func (b *bodyFlow) paramIndex(e ast.Expr) (int, bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return 0, false
	}
	for i, p := range allParams(b.t.funcObj(b.fd).Type().(*types.Signature)) {
		if b.t.info.Uses[id] == p {
			return i, true
		}
	}
	return 0, false
}

// callUse gives the use of e, the argument j (the receiver is 0) of a call
// that is not a builtin or a conversion, and whether the result can hold
// the memory of e.
func (b *bodyFlow) callUse(c *ast.CallExpr, e ast.Expr, j int, st flowState) (use memUse, result bool) {
	use, result = b.calleeUse(c, e, j, st)
	if result {
		ty := b.t.typeOf(c)
		for i, n := 0, resultCount(ty); i < n; i++ {
			if _, ok := resultType(ty, i).Underlying().(*types.Signature); ok {
				return use | usedWrite, false // an iterator over the memory
			}
		}
	}
	return use, result
}

func resultCount(ty types.Type) int {
	if tup, ok := ty.(*types.Tuple); ok {
		return tup.Len()
	}
	return 1
}

func resultType(ty types.Type, i int) types.Type {
	if tup, ok := ty.(*types.Tuple); ok {
		return tup.At(i).Type()
	}
	return ty
}

func (b *bodyFlow) calleeUse(c *ast.CallExpr, e ast.Expr, j int, st flowState) (use memUse, result bool) {
	t := b.t
	fn := t.callee(c)
	if fn == nil {
		return usedWrite, false // a function value or a function literal
	}
	fn = fn.Origin()
	recv := fn.Type().(*types.Signature).Recv()
	if fn.Pkg() == nil {
		return t.namedUse(fn.Name(), 0) & usedWrite, false // err.Error()
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		if recv != nil && types.IsInterface(recv.Type()) {
			use = b.dynamicUse(c, fn, j)
		} else {
			use = t.paramUse(fn, j)
			if use&usedDynamic != 0 && fn.Pkg() != t.pkg {
				return usedWrite, false
			}
		}
		// An opaque part of the parameter holds the memory of e, if e is not a
		// parameter with the same type.
		if use&opaqueResult != 0 {
			use |= usedResult
		}
		if use&opaqueWrite != 0 && !(st.direct && types.Identical(t.typeOf(e), paramType(fn, c, j))) {
			use |= usedWrite
		}
		use &^= opaqueResult
		if !st.whole {
			use &^= usedAppend
		}
		if use&usedCalls != 0 && t.methodWrites(t.typeOf(e)) {
			return use | usedWrite, false
		}
		return use &^ usedResult, use&usedResult != 0
	}
	if t.otherModule(fn.Pkg()) || t.callsBack(c, e) {
		return usedWrite, false
	}
	if t.takesInterface(c) && t.holdsInterface(t.typeOf(e)) {
		use = usedCalls // the caller can know the type of the value
	}
	r, ok := stdReadsOf(fn)
	switch {
	case ok && (j < r.from || r.to > 0 && j >= r.to):
		return usedWrite, false
	case ok && j == 0 && recv != nil && types.IsInterface(recv.Type()):
		return usedWrite, false // what the method does with its value is not known
	case ok && slices.ContainsFunc(r.calls, func(m string) bool { return t.namedUse(m, 1)&usedWrite != 0 }):
		return usedWrite, false // a method of the program gets the memory
	case fn.FullName() == "fmt.Errorf":
		return use, wrapped(t.typeOf(e), c.Ellipsis.IsValid())
	case recv != nil && types.IsInterface(recv.Type()) && t.namedUse(fn.Name(), j)&usedWrite != 0:
		return usedWrite, false // io.Writer.Write of a type of the program
	case ok && (r.alias || r.elems && b.keepsIn(paramType(fn, c, j), e)):
		return use, true
	case ok:
		return use, false
	case strings.HasPrefix(fn.Name(), "Append") || recv != nil && fn.Name() == "Sum":
		if st.whole && (recv == nil && j == 0 || recv != nil && j == 1) {
			return usedWrite | usedAppend, false
		}
		return usedWrite, false
	case !t.modelsCall(c):
		return usedWrite, false
	}
	written := t.inoutArgs(c)
	for _, a := range written {
		if a.Pos() <= e.Pos() && e.End() <= a.End() {
			return usedWrite, false
		}
	}
	if len(written) > 0 {
		// What it writes can keep e (sync.Map.Store), or the elements of e.
		if b.keepsIn(paramType(fn, c, j), e) {
			return usedWrite, false
		}
	}
	return use, true
}

// keepsIn tells if a function that keeps the value or the elements of its
// argument e keeps memory of it. A slice or a map in a parameter of a type for
// one gives only its elements.
func (b *bodyFlow) keepsIn(param types.Type, e ast.Expr) bool {
	switch param.Underlying().(type) {
	case *types.Slice, *types.Map:
		return b.elemsHold(e)
	}
	tp, ok := param.(*types.TypeParam)
	return !ok || !isCollection(tp) || b.elemsHold(e)
}

// isCollection tells if each type argument of tp is a slice or a map.
func isCollection(tp *types.TypeParam) bool {
	switch typeparamsCore(tp).(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return false
}

// typeparamsCore gives the underlying type of the constraint of tp if it has one
// type, as ~[]E.
func typeparamsCore(tp *types.TypeParam) types.Type {
	i, ok := tp.Constraint().Underlying().(*types.Interface)
	if !ok || i.NumEmbeddeds() != 1 {
		return nil
	}
	if u, ok := i.EmbeddedType(0).(*types.Union); ok && u.Len() == 1 {
		return u.Term(0).Type().Underlying()
	}
	return i.EmbeddedType(0).Underlying()
}

// paramType gives the type of the parameter j of fn (the receiver is 0) for
// the call c.
func paramType(fn *types.Func, c *ast.CallExpr, j int) types.Type {
	sig := fn.Type().(*types.Signature)
	ps := allParams(sig)
	if sig.Variadic() && !c.Ellipsis.IsValid() && j >= len(ps)-1 {
		// One of the values of a variadic parameter.
		if s, ok := ps[len(ps)-1].Type().Underlying().(*types.Slice); ok {
			return s.Elem()
		}
		j = len(ps) - 1
	}
	return ps[j].Type()
}

func isUintptr(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uintptr
}

// wrapped tells if fmt.Errorf can keep a value of type ty for %w: if it can
// be an error. With slice, ty is the type of the slice of the values.
func wrapped(ty types.Type, slice bool) bool {
	if s, ok := ty.Underlying().(*types.Slice); ok && slice {
		ty = s.Elem()
	}
	e := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
	return isTypeParam(ty) || types.IsInterface(ty) || types.Implements(ty, e)
}

// dynamicUse gives what the call c of the interface method fn can do with its
// argument j. The call is known if the value is a parameter of the function
// and its type is an interface of the package. In the
// translated code the value then has a type of the package (there is no other
// case in the model), so the method is one of the methods of the package and
// of its imports with that name. A trusted body can make other values: one
// of this package needs a conversion that opensMethod finds, and one of a
// package that imports this one sees usedDynamic.
func (b *bodyFlow) dynamicUse(c *ast.CallExpr, fn *types.Func, j int) memUse {
	t := b.t
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return usedWrite
	}
	n, ok := types.Unalias(t.typeOf(sel.X)).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || t.opensMethod(fn) {
		return usedWrite
	}
	if _, ok := b.paramIndex(sel.X); !ok {
		return usedWrite
	}
	for _, id := range b.uses[t.info.Uses[ast.Unparen(sel.X).(*ast.Ident)].(*types.Var)] {
		if b.assigned(id) {
			return usedWrite
		}
	}
	return usedDynamic | t.namedUse(fn.Name(), j)
}

// namedUse gives what the methods with the name in the program that this
// package sees can do with their argument j.
func (t *translator) namedUse(name string, j int) (use memUse) {
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			ty, ok := types.Unalias(p.Scope().Lookup(n).Type()).(*types.Named)
			if !ok || types.IsInterface(ty) {
				continue
			}
			for i := 0; i < ty.NumMethods(); i++ {
				if m := ty.Method(i); m.Name() == name {
					use |= t.paramUse(m, j)
				}
			}
		}
	}
	return use
}

// assigned tells if the variable id gets a value there or can get one through
// its address.
func (b *bodyFlow) assigned(id *ast.Ident) bool {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.AssignStmt:
			return slices.Contains(p.Lhs, e)
		case *ast.UnaryExpr:
			return p.Op == token.AND
		case *ast.RangeStmt:
			return p.X != e
		default:
			return false
		}
	}
}

// opensMethod tells if the package can make a value of one of its
// interfaces with the method fn from a value of a type that it does not
// know: with a type assertion or a type switch, or from an interface of the
// standard library or of another package, an interface with no name or a type
// parameter that has the method, or if it has a value with such a method
// that the program does not declare (sort.IntSlice, also embedded).
func (t *translator) opensMethod(fn *types.Func) bool {
	if t.openMethods == nil {
		t.openMethods = map[string][]types.Type{}
		add := func(m types.Object) { t.openMethods[m.Name()] = append(t.openMethods[m.Name()], m.Type()) }
		open := func(ty types.Type) {
			if ty == nil {
				return
			}
			if i, ok := ty.Underlying().(*types.Interface); ok {
				for k := 0; k < i.NumMethods(); k++ {
					add(i.Method(k))
				}
			}
		}
		seen := map[types.Type]bool{}
		value := func(ty types.Type) {
			ty = types.Unalias(ty)
			if ty == nil || seen[ty] {
				return
			}
			seen[ty] = true
			if types.IsInterface(ty) || isTypeParam(ty) {
				return
			}
			if _, ok := ty.Underlying().(*types.Pointer); !ok {
				ty = types.NewPointer(ty) // has the methods of ty too
			}
			set := types.NewMethodSet(ty)
			for i := 0; i < set.Len(); i++ {
				if m := set.At(i).Obj(); m.Pkg() != t.pkg && !t.isDep(m.Pkg()) {
					add(m)
				}
			}
		}
		for _, o := range t.info.Defs {
			if v, ok := o.(*types.Var); ok {
				value(v.Type())
			}
		}
		for e, tv := range t.info.Types {
			if tup, ok := tv.Type.(*types.Tuple); ok {
				for i := 0; i < tup.Len(); i++ {
					value(tup.At(i).Type())
				}
			} else if tv.IsValue() {
				value(tv.Type)
			}
			switch e := e.(type) {
			case *ast.TypeAssertExpr:
				if e.Type != nil {
					open(t.typeOf(e.Type))
				}
				continue
			case *ast.InterfaceType:
				continue // the declaration of an interface
			}
			if tv.Type == nil {
				continue
			}
			ty := types.Unalias(tv.Type)
			if n, ok := ty.(*types.Named); isError(ty) || ok && n.Obj().Pkg() == t.pkg {
				continue
			}
			open(ty)
		}
		for _, f := range t.files {
			ast.Inspect(f, func(n ast.Node) bool {
				if s, ok := n.(*ast.TypeSwitchStmt); ok {
					for _, c := range s.Body.List {
						for _, e := range c.(*ast.CaseClause).List {
							open(t.typeOf(e))
						}
					}
				}
				return true
			})
		}
	}
	generic := func(ty types.Type) bool { return hasTypeParam(ty, map[types.Type]bool{}) }
	return slices.ContainsFunc(t.openMethods[fn.Name()], func(ty types.Type) bool {
		return generic(fn.Type()) || generic(ty) || types.Identical(ty, fn.Type())
	})
}

// stdReadsOf gives the entry of stdReads of fn.
func stdReadsOf(fn *types.Func) (readOnly, bool) {
	r, ok := stdReads[fn.Pkg().Path()+"."+funcKey(fn)]
	if !ok && fn.Type().(*types.Signature).Recv() == nil {
		r, ok = stdReads[fn.Pkg().Path()+".*"]
	}
	return r, ok
}

// elemsHold tells if the elements of the slice or the map e hold memory: a
// copy of it then shares that memory.
func (b *bodyFlow) elemsHold(e ast.Expr) bool {
	switch u := b.t.typeOf(e).Underlying().(type) {
	case *types.Slice:
		return holdsVisible(u.Elem())
	case *types.Map:
		return holdsVisible(u.Key()) || holdsVisible(u.Elem())
	}
	return true
}

// modelsCall tells if go2lean has a model of the call c of a function of
// the standard library: then inoutArgs gives what it writes.
func (t *translator) modelsCall(c *ast.CallExpr) bool {
	if t.stateOpOf(c) != nil {
		return true
	}
	if _, ok := t.bigMethodOf(c); ok {
		return true
	}
	fn := t.callee(c)
	m, ok := t.stdModel(fn)
	return ok && !m.sortIface
}

// callsBack tells if the call c of a function of the standard library can
// give the memory of its argument e to code of the program: a function
// argument gets an element of e, or the function calls a method of a value
// in e (fmt.Sprint calls String).
func (t *translator) callsBack(c *ast.CallExpr, e ast.Expr) bool {
	for _, a := range c.Args {
		if s, ok := t.typeOf(a).Underlying().(*types.Signature); ok {
			for i := 0; i < s.Params().Len(); i++ {
				if holdsVisible(s.Params().At(i).Type()) {
					return true
				}
			}
		}
	}
	return t.takesInterface(c) && t.methodWrites(t.typeOf(e))
}

// methodWrites tells if a method of libraryCalls of a value in a value of type
// ty can write its receiver. In an interface the value can be of each type
// of the package.
func (t *translator) methodWrites(ty types.Type) (writes bool) {
	visit := func(m *types.Func) {
		writes = writes || libraryCalls[m.Name()] && t.paramUse(m, 0)&usedWrite != 0
	}
	t.dynMethods(ty, visit)
	if t.holdsInterface(ty) {
		for _, m := range t.allMethods() {
			visit(m)
		}
	}
	return writes
}

// libraryCalls are the methods of a value of the program that the functions
// of stdReads and the functions with a model can call.
var libraryCalls = map[string]bool{"Error": true, "Format": true, "GoString": true, "String": true, "Is": true, "As": true, "Unwrap": true,
	"MarshalJSON": true, "MarshalText": true, "MarshalXML": true, "MarshalXMLAttr": true, "IsZero": true,
	"Len": true, "Less": true, "Swap": true, "Read": true, "Write": true, "Set": true, "LogValue": true, "Lock": true, "Unlock": true}

// readOnly is an entry of stdReads.
type readOnly struct {
	alias bool // a result can share the memory of an argument
	elems bool // a result has the elements of an argument, but not its memory
	from  int  // the first argument that it only reads (the receiver is 0)
	to    int  // the first argument after these, or 0
	// calls are methods that can get the memory of the argument. The rule for
	// them is that they do not write it, but one of the program can.
	calls []string
}

// stdReads are the functions of the standard library with no model, or not
// for each use, that write no memory of an argument and keep none:
// pkg.F, pkg.T.M or pkg.* for each function of the package.
var stdReads = map[string]readOnly{
	"bytes.*":                                 {alias: true},
	"bytes.Clone":                             {},
	"bytes.Join":                              {},
	"bytes.Map":                               {},
	"bytes.NewReader":                         {calls: []string{"Write"}},
	"bytes.Repeat":                            {},
	"bytes.Replace":                           {},
	"bytes.ReplaceAll":                        {},
	"bytes.ToLower":                           {},
	"bytes.ToUpper":                           {},
	"bytes.ToValidUTF8":                       {},
	"compress/gzip.Writer.Write":              {from: 1},
	"crypto/ed25519.Sign":                     {},
	"crypto/ed25519.Verify":                   {},
	"crypto/hmac.Equal":                       {},
	"crypto/hmac.New":                         {from: 1},
	"crypto/md5.Sum":                          {},
	"crypto/sha1.Sum":                         {},
	"crypto/sha256.Sum224":                    {},
	"crypto/sha256.Sum256":                    {},
	"crypto/sha512.Sum384":                    {},
	"crypto/sha512.Sum512":                    {},
	"crypto/subtle.ConstantTimeCompare":       {},
	"encoding/base32.Encoding.EncodeToString": {},
	"encoding/base64.Encoding.EncodeToString": {},
	"encoding/binary.Size":                    {},
	"encoding/binary.Uvarint":                 {},
	"encoding/binary.Varint":                  {},
	"encoding/binary.bigEndian.Uint16":        {},
	"encoding/binary.bigEndian.Uint32":        {},
	"encoding/binary.bigEndian.Uint64":        {},
	"encoding/binary.littleEndian.Uint16":     {},
	"encoding/binary.littleEndian.Uint32":     {},
	"encoding/binary.littleEndian.Uint64":     {},
	"encoding/hex.Dump":                       {},
	"encoding/hex.EncodeToString":             {},
	"encoding/json.Marshal":                   {},
	"encoding/json.MarshalIndent":             {},
	"encoding/json.Unmarshal":                 {to: 1, calls: []string{"UnmarshalJSON", "UnmarshalText"}},
	"encoding/json.Valid":                     {},
	"encoding/xml.Marshal":                    {},
	"encoding/xml.MarshalIndent":              {},
	"errors.Join":                             {elems: true},
	"fmt.Errorf":                              {},
	"fmt.Fprint":                              {from: 1},
	"fmt.Fprintf":                             {from: 1},
	"fmt.Fprintln":                            {from: 1},
	"fmt.Print":                               {},
	"fmt.Printf":                              {},
	"fmt.Println":                             {},
	"fmt.Sprint":                              {},
	"fmt.Sprintf":                             {},
	"fmt.Sprintln":                            {},
	"hash/adler32.Checksum":                   {},
	"hash/crc32.Checksum":                     {},
	"hash/crc32.ChecksumIEEE":                 {},
	"hash/crc32.Update":                       {},
	"hash/crc64.Checksum":                     {},
	"hash/crc64.Update":                       {},
	"io.StringWriter.WriteString":             {},
	"io.Writer.Write":                         {},
	"log.Print":                               {},
	"log.Printf":                              {},
	"log.Println":                             {},
	"log/slog.Debug":                          {},
	"log/slog.Error":                          {},
	"log/slog.Info":                           {},
	"log/slog.Warn":                           {},
	"maps.All":                                {elems: true},
	"maps.Clone":                              {elems: true},
	"maps.Keys":                               {elems: true},
	"maps.Values":                             {elems: true},
	"os.File.Write":                           {},
	"os.WriteFile":                            {},
	"os/exec.Command":                         {},
	"reflect.DeepEqual":                       {},
	"reflect.TypeOf":                          {},
	"reflect.Value.IsNil":                     {},
	"reflect.Value.IsValid":                   {},
	"reflect.Value.IsZero":                    {},
	"reflect.Value.Kind":                      {},
	"reflect.Value.Len":                       {},
	"reflect.Value.NumField":                  {},
	"reflect.Value.Type":                      {},
	"reflect.ValueOf":                         {alias: true},
	"reflect.flag.Kind":                       {},
	"regexp.Match":                            {},
	"regexp.Regexp.Find":                      {alias: true},
	"regexp.Regexp.FindAll":                   {alias: true},
	"regexp.Regexp.FindIndex":                 {},
	"regexp.Regexp.FindSubmatch":              {alias: true},
	"regexp.Regexp.Match":                     {},
	"regexp.Regexp.ReplaceAll":                {},
	"slices.All":                              {elems: true},
	"slices.BinarySearch":                     {},
	"slices.BinarySearchFunc":                 {},
	"slices.Clone":                            {elems: true},
	"slices.Compare":                          {},
	"slices.Concat":                           {elems: true},
	"slices.Contains":                         {},
	"slices.ContainsFunc":                     {},
	"slices.Equal":                            {},
	"slices.EqualFunc":                        {},
	"slices.Index":                            {},
	"slices.IndexFunc":                        {},
	"slices.IsSorted":                         {},
	"slices.IsSortedFunc":                     {},
	"slices.Max":                              {elems: true},
	"slices.MaxFunc":                          {elems: true},
	"slices.Min":                              {elems: true},
	"slices.MinFunc":                          {elems: true},
	"slices.Values":                           {elems: true},
	"sort.Float64sAreSorted":                  {},
	"sort.IntsAreSorted":                      {},
	"sort.SearchFloat64s":                     {},
	"sort.SearchInts":                         {},
	"sort.SearchStrings":                      {},
	"sort.StringsAreSorted":                   {},
	"strings.*":                               {},
	"unicode/utf8.DecodeLastRune":             {},
	"unicode/utf8.DecodeRune":                 {},
	"unicode/utf8.FullRune":                   {},
	"unicode/utf8.RuneCount":                  {},
	"unicode/utf8.Valid":                      {},
}
