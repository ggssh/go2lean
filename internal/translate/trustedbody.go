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
type memUse uint16

const (
	usedWrite  memUse = 1 << iota // it can write it
	usedResult                    // a result can share it
	// usedHidden: a result can share it in an opaque value (hides): an error, a
	// function or an interface of the standard library.
	usedHidden
	// usedKeep: it can put it in a place that lives after the call, or go2lean
	// does not know where it goes (issue #911, trustedkeep.go). It comes with
	// usedWrite.
	usedKeep
	usedLater   // it can write it after it returns, in a goroutine (issue #906)
	usedCalls   // the library can call a method of it (libraryCalls)
	usedDynamic // as dynamicUse says, if each value in an interface of the package has a type of the package
	usedGiven   // it gives it to a function that it gets in a parameter: the caller knows what that does
	usedAppend  // it can append to the slice: a write past its end, which a longer slice of the caller sees
	// The same as usedWrite (and usedKeep) and usedResult, for memory that the function gets
	// in a value that the caller cannot follow either (opaque). The
	// translated code has a model of these values with no memory, but another
	// trusted body can put a slice in one.
	opaqueWrite
	opaqueResult
)

// usedLost is a use that go2lean does not follow.
const usedLost = usedWrite | usedKeep

// opaqueUse gives use for memory in an opaque value.
func opaqueUse(use memUse) memUse {
	out := use &^ (usedWrite | usedKeep | usedLater | usedResult | usedHidden | usedAppend)
	if use&usedWrite != 0 {
		out |= opaqueWrite
	}
	if use&(usedResult|usedHidden) != 0 {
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
	// kinds tells which results of a call that gives more than one can have
	// the memory: usedResult and usedHidden, or 0 if each one can.
	kinds memUse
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
	late    []lateCode           // the code that can run after the function returns
	waited  []ast.Node           // the start of each goroutine that the body waits for
	fresh   map[*types.Var]uint8 // see isFresh
	escapes map[*ast.FuncLit]int // see litRuns
	// followed is the type of the parameter that param follows, or nil.
	followed types.Type
	// pass is the last pass of findParamUses that ran the body, and asked are
	// the functions whose uses it asked for.
	pass  int
	asked map[*types.Func]bool
}

func (t *translator) newBodyFlow(fd *ast.FuncDecl) *bodyFlow {
	b := &bodyFlow{t: t, fd: fd, parent: map[ast.Node]ast.Node{}, uses: map[*types.Var][]*ast.Ident{}, results: map[*types.Var]bool{}, asked: map[*types.Func]bool{}}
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
	b.fresh, b.escapes = map[*types.Var]uint8{}, map[*ast.FuncLit]int{}
	b.findLate()
	return b
}

// findParamUses computes paramUses: for each function of the package and
// each parameter (the receiver is 0), what it can do with its memory. It is
// a fixed point over the calls, from no use.
func (t *translator) findParamUses() {
	t.paramUses, t.allUses = map[*types.Func][]memUse{}, nil
	var flows []*bodyFlow
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body != nil {
			flows = append(flows, t.newBodyFlow(fd))
			t.paramUses[fn] = make([]memUse, len(allParams(fn.Type().(*types.Signature))))
		}
	})
	// changed has, for each function, the pass that changed its uses last.
	changed, pass := map[*types.Func]int{}, 0
	for last := 0; last == pass; {
		pass++
		for _, b := range flows {
			fn := t.funcObj(b.fd)
			if b.pass > 0 {
				// The body gives the same uses again if it asked for none that
				// changed after it ran.
				again := false
				for g := range b.asked {
					again = again || changed[g] >= b.pass
				}
				if !again {
					continue
				}
			}
			b.pass = pass
			t.bodyRuns++
			t.asked = b.asked
			for i, p := range allParams(fn.Type().(*types.Signature)) {
				// param can give less for more uses of the calls (a value that is
				// lost is in no result), so a use stays: else this may not end.
				if use := t.paramUses[fn][i] | b.param(p); use != t.paramUses[fn][i] {
					t.paramUses[fn][i] = use
					// nil is each method (methodUses).
					changed[fn], changed[nil], last = pass, pass, pass
					t.allUses = nil
				}
			}
			t.asked = nil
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
		if use&usedLater != 0 {
			what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory of its parameter " + p.Name() + " after it returns, in a goroutine or through a value that the standard library keeps"
			t.unsupportedFix(f.fd, what,
				what+": the model of a call has no effect after its return (issue #906)",
				"Wait for the goroutine: go2lean sees it for a local sync.WaitGroup w, with w.Add(1) before the go statement, defer w.Done() first in the goroutine, and w.Wait() as a statement of the function body.")
			return
		}
		if where := t.carries(f.sig, p, use); where != "" {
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
		if slices.Contains(t.inout[fn], i) {
			if where := t.keepsShared(f.sig, p); where != "" && use&usedKeep != 0 {
				what := "the //lean:trusted function " + f.fd.Name.Name + " can keep the memory of its parameter " + p.Name() + " in " + where
				t.unsupportedFix(f.fd, what,
					what+": the model does not know that the two share memory, so a later write to one would not change the other (issue #911)",
					"Store the value, or a copy of it, in code that go2lean translates. If the body does not keep the parameter, use it without a function literal that escapes, reflect or unsafe.")
				return
			}
			continue
		}
		if use&usedWrite == 0 {
			continue
		}
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory in its parameter " + p.Name() + " of type " + types.TypeString(p.Type(), t.qualifier)
		t.unsupportedFix(f.fd, what,
			what+": go2lean does not know that each use of the parameter in the body only reads it, and the model gives back the final value only of a slice, a map or a pointer (issue #892)",
			"Give the function the slice, the map or a pointer, or the parts that it needs (numbers and strings).")
		return
	}
}

// carries tells where a function with the signature sig and the use use of its
// parameter p can give the memory of p back in a value whose model has no
// memory: "its result", or another parameter that it can write. It is "" if
// there is no such place. With usedHidden go2lean saw the memory go to such a
// result. Else it does not know each way of the memory, so each use other than
// a plain read can put it there. An error is such a place if it can hold the
// memory (errorHolds). But if go2lean knows where the memory went (no usedKeep),
// and the program has no such error of its own (errorsMade), it is not.
func (t *translator) carries(sig *types.Signature, p *types.Var, use memUse) string {
	if use&usedHidden != 0 {
		return "its result"
	}
	if use&(usedLost|usedResult) == 0 && (use&usedCalls == 0 || opaque(p.Type())) {
		return ""
	}
	hides := func(ty types.Type) bool {
		return hiding(ty, func() bool {
			return t.errorHolds(p.Type()) && (use&usedKeep != 0 || t.holdsError(p.Type()) || t.errorsMade())
		})
	}
	for i := 0; i < sig.Results().Len(); i++ {
		if hides(sig.Results().At(i).Type()) {
			return "its result"
		}
	}
	for _, q := range allParams(sig) {
		switch q.Type().Underlying().(type) {
		case *types.Slice, *types.Map, *types.Pointer:
			if q != p && holdsVisible(q.Type()) && hides(q.Type()) {
				return "its parameter " + q.Name()
			}
		}
	}
	return ""
}

// hiding tells if a value of type ty can have an opaque value that holds
// memory: a function, an interface of the standard library, or an error if errs
// gives true.
func hiding(ty types.Type, errs func() bool) (found bool) {
	typesIn(ty, func(ty types.Type) {
		switch _, isFunc := ty.Underlying().(*types.Signature); {
		case isError(ty):
			found = found || errs()
		case isFunc, types.IsInterface(ty) && opaque(ty):
			found = true
		}
	})
	return found
}

// holdsKind tells if a result of type ty can have the memory that the uses kinds
// (usedResult, usedHidden) say: 0 is each one.
func holdsKind(ty types.Type, kinds memUse) bool {
	if kinds == 0 {
		return holdsVisible(ty)
	}
	return kinds&usedResult != 0 && !opaque(ty) || kinds&usedHidden != 0 && hiding(ty, func() bool { return true })
}

// resultKinds gives usedResult and usedHidden for a value of type ty.
func resultKinds(ty types.Type) (kinds memUse) {
	if !opaque(ty) {
		kinds |= usedResult
	}
	if hiding(ty, func() bool { return true }) {
		kinds |= usedHidden
	}
	return kinds
}

// errorHolds tells if an error can hold memory of a value of the type param:
// the program has a type of an error with memory in it, or the value can
// have an error or a pointer that is one.
func (t *translator) errorHolds(param types.Type) bool {
	if t.holdsError(param) {
		return true
	}
	return t.declaresMemError() || t.stdErrorHolds(param)
}

// stdErrorHolds tells if an error type of a package of the standard library
// that the program imports has a place for memory of a value of the type param
// (exec.ExitError.Stderr). The interfaces in these types (net.OpError.Addr) hold
// values of the library.
func (t *translator) stdErrorHolds(param types.Type) bool {
	src := t.memPlaces(param)
	for _, p := range append(t.programImports(), t.pkg) {
		for _, q := range p.Imports() {
			if !isStdPath(q.Path()) {
				continue
			}
			for _, n := range q.Scope().Names() {
				tn, ok := q.Scope().Lookup(n).(*types.TypeName)
				if !ok || !tn.Exported() || types.IsInterface(tn.Type()) || !t.isErrorType(tn.Type()) {
					continue
				}
				if n, ok := tn.Type().(*types.Named); ok && n.TypeParams().Len() > 0 {
					continue
				}
				places := t.memPlaces(types.NewPointer(tn.Type()))
				places.slots = slices.DeleteFunc(places.slots, func(s memSlot) bool { return types.IsInterface(s.ty) })
				if places.takes(src) {
					return true
				}
			}
		}
	}
	return false
}

// isErrorType tells if ty or a pointer to it is an error.
func (t *translator) isErrorType(ty types.Type) bool {
	m, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, t.pkg, "Error")
	return m != nil
}

// holdsError tells if a value of type ty can be an error with memory in it, or
// has one: an interface, a type parameter or an error type.
func (t *translator) holdsError(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		found = found || isTypeParam(ty) || types.IsInterface(ty) && !opaque(ty) || !types.IsInterface(ty) && t.isErrorType(ty)
	})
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
	if t.asked != nil {
		t.asked[fn] = true
	}
	uses := t.paramUses[fn]
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		if s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]; s != nil {
			uses = s.uses
		}
	}
	if j >= len(uses) {
		return usedLost // not known: it has no body
	}
	return uses[j]
}

// param gives what the body does with the memory of the parameter p: with p,
// and with each local variable that can take a value from its memory.
func (b *bodyFlow) param(p *types.Var) (use memUse) {
	if !holdsVisible(p.Type()) {
		return 0
	}
	b.followed = p.Type()
	for _, id := range b.uses[p] {
		use |= b.memory(id, flowState{direct: true, whole: true})
	}
	b.followed = nil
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
	use = b.at(e, b.use(e, st, flow))
	for len(todo) > 0 {
		l := todo[0]
		todo = todo[1:]
		if b.results[l.v] {
			if l.st.opaque {
				use |= opaqueResult
			} else {
				use |= resultKinds(l.v.Type())
			}
		}
		for _, id := range b.uses[l.v] {
			use |= b.at(id, b.use(id, l.st, flow))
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

func isIterator(ty types.Type) bool {
	_, ok := ty.Underlying().(*types.Signature)
	return ok
}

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
	id := e
	// before is the use of the memory outside of an opaque value.
	var before memUse
	toOpaque := func() {
		if !st.opaque {
			before, use, st.opaque = use, 0, true
		}
	}
	defer func() {
		if st.opaque {
			use = before | opaqueUse(use)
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
				return use | usedLost
			}
			if s.Kind() != types.FieldVal {
				if _, ok := t.typeOf(e).Underlying().(*types.Interface); ok && st.direct && opaque(t.typeOf(e)) {
					toOpaque()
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
					return use | usedLost // a key, which m[k] = v keeps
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
				return use | usedWrite
			}
			return use
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				if st.shared {
					return use | usedWrite
				}
				return use
			}
		case *ast.RangeStmt:
			if p.X != e {
				if st.shared {
					return use | usedWrite
				}
				return use
			}
		}
		// The value of e.
		if r, ok := up.(*ast.RangeStmt); !holdsVisible(t.typeOf(e)) && !(ok && r.X == e && isIterator(t.typeOf(e))) {
			return use
		}
		if st.direct && opaque(t.typeOf(e)) {
			toOpaque()
		}
		switch p := up.(type) {
		case *ast.AssignStmt:
			if p.Tok == token.ASSIGN && b.movesBack(p, id) {
				return use
			}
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
				return use | usedLost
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
				return use | usedLost
			}
			for _, cc := range sw.Body.List {
				if v, ok := t.info.Implicits[cc].(*types.Var); ok {
					flow(v, flowState{opaque: st.opaque, whole: st.whole})
				}
			}
			return use
		case *ast.CallExpr:
			u, result := b.arg(p, e, st, flow)
			use |= u
			if result == 0 || use&usedKeep != 0 {
				return use
			}
			if result&opaqueResult != 0 {
				toOpaque()
			}
			if resultCount(t.typeOf(p)) > 1 {
				st.kinds = result
			}
			e = p
		case *ast.ReturnStmt:
			if b.inLit(p) {
				return use | usedLost // the caller of the function literal gets it
			}
			// A deferred function literal can use a named result after this.
			res := t.funcObj(b.fd).Type().(*types.Signature).Results()
			to := flowState{opaque: st.opaque, whole: st.whole}
			if i := slices.Index(p.Results, e); len(p.Results) == res.Len() {
				flow(res.At(i), to)
				return use | resultKinds(res.At(i).Type())
			}
			for i := 0; i < res.Len(); i++ {
				if holdsKind(res.At(i).Type(), st.kinds) {
					flow(res.At(i), to)
					use |= resultKinds(res.At(i).Type())
				}
			}
			return use
		case *ast.RangeStmt:
			switch t.typeOf(e).Underlying().(type) {
			case *types.Slice, *types.Array, *types.Map, *types.Pointer:
			case *types.Signature:
				// An iterator of the library over the memory (callUse): the
				// loop writes it, or the library gives a part of it.
				use |= usedWrite
			case *types.Chan:
			default:
				return use | usedLost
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
		case *ast.UnaryExpr:
			if p.Op != token.ARROW {
				return use | usedLost
			}
			e = p // a value that the function put in the channel
		case *ast.SendStmt:
			if p.Chan == e {
				return use | usedWrite
			}
			return use | b.sink(p.Chan, st, flow)
		case *ast.ExprStmt, *ast.CaseClause, *ast.SwitchStmt:
			return use
		default:
			return use | usedLost
		}
		st.shared = true
		st.direct = false
	}
}

// into gives the use of the value i of n values, for an assignment to lhs:
// a local variable takes it, or a field of one. Any other place keeps it.
func (b *bodyFlow) into(lhs []ast.Expr, i, n int, st flowState, flow flowTo) (use memUse) {
	t := b.t
	kinds := st.kinds
	if st.kinds = 0; len(lhs) == n {
		lhs, kinds = lhs[i:i+1], 0
	} else {
		st.direct = false
	}
	for _, l := range lhs {
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" {
			continue
		}
		if !holdsKind(t.typeOf(l), kinds) {
			continue
		}
		to := st
		for done := false; !done; {
			switch x := ast.Unparen(l).(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[x]; s == nil || s.Indirect() {
					use |= b.store(l, 1, st, flow)
					done = true
					break
				}
				l, to.direct = x.X, false
			case *ast.IndexExpr:
				if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
					use |= b.store(l, 1, st, flow)
					done = true
					break
				}
				l, to.direct = x.X, false
			case *ast.Ident:
				v, _ := t.info.ObjectOf(x).(*types.Var)
				if v == nil || isGlobalVar(v) {
					return use | usedLost
				}
				flow(v, to)
				done = true
			default:
				use |= b.store(l, 1, st, flow)
				done = true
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
		return usedLost
	}
	// A method with a pointer receiver on a value gets its address.
	if !holdsVisible(b.t.typeOf(e)) && !st.shared {
		return 0
	}
	use, result := b.callUse(c, e, 0, st, flow)
	if result != 0 && use&usedKeep == 0 {
		to := flowState{shared: true, opaque: st.opaque, whole: st.whole}
		if resultCount(b.t.typeOf(c)) > 1 {
			to.kinds = result
		}
		use |= b.use(c, to, flow)
	}
	return use
}

// bothKinds is a call whose results can all hold the memory of the argument.
const bothKinds = usedResult | usedHidden

// arg gives the use of e, an argument of the call c, and which results can hold
// the memory of e (usedResult, usedHidden).
func (b *bodyFlow) arg(c *ast.CallExpr, e ast.Expr, st flowState, flow flowTo) (use, result memUse) {
	t := b.t
	i := slices.Index(c.Args, e)
	if i < 0 {
		return usedLost, 0
	}
	if resultCount(t.typeOf(e)) > 1 { // f(g(s)) for a g with two results
		if fn := t.callee(c); fn == nil || fn.Pkg() == nil || !t.readsAll(fn) {
			return usedLost, 0
		}
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if isUintptr(t.typeOf(e)) && !holdsVisible(tv.Type) {
			return usedLost, 0 // the address as another integer
		}
		return 0, bothKinds
	}
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch bi.Name() {
			case "len", "cap", "print", "println", "Sizeof", "Alignof", "Offsetof":
				return 0, 0
			case "append":
				if i > 0 {
					if c.Ellipsis.IsValid() && !b.elemsHold(e) {
						return 0, 0
					}
					// The memory after the end of the first argument takes it too.
					return b.appendSink(c, st, flow), bothKinds
				}
				if st.whole && b.mayBeParam(t.typeOf(e)) {
					return usedWrite | usedAppend, bothKinds
				}
				return usedWrite, bothKinds
			case "copy":
				if i == 0 {
					return usedWrite, 0
				}
				if !b.elemsHold(e) {
					return 0, 0
				}
				return b.sink(c.Args[0], st, flow), 0
			case "delete", "clear", "close":
				if i == 0 {
					return usedWrite, 0
				}
			}
			return usedLost, 0 // also panic: recover gives the value back
		}
	}
	fn := t.callee(c)
	if fn != nil && fn.Type().(*types.Signature).Recv() != nil {
		i++
	}
	return b.callUse(c, e, i, st, flow)
}

// mayBeParam tells if a slice of type ty can be the parameter that param
// follows, or a part of it or of what it points to, and not one of the slices
// that have it as an element.
func (b *bodyFlow) mayBeParam(ty types.Type) bool {
	seen := map[types.Type]bool{}
	for p := b.followed; p != nil && !seen[p]; {
		if seen[p] = true; pointsInto(ty, p) {
			return true
		}
		ptr, ok := p.Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		p = ptr.Elem()
	}
	return true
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
// that is not a builtin or a conversion, and which results can hold the memory
// of e.
func (b *bodyFlow) callUse(c *ast.CallExpr, e ast.Expr, j int, st flowState, flow flowTo) (use, result memUse) {
	use, result = b.calleeUse(c, e, j, st, flow)
	if result != 0 {
		ty := b.t.typeOf(c)
		for i, n := 0, resultCount(ty); i < n; i++ {
			if _, ok := resultType(ty, i).Underlying().(*types.Signature); ok && result&usedHidden != 0 {
				if r, ok := b.parent[c].(*ast.RangeStmt); ok && r.X == c && n == 1 {
					return use, result // for x := range bytes.Lines(s)
				}
				return use | usedLost, 0 // an iterator over the memory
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

func (b *bodyFlow) calleeUse(c *ast.CallExpr, e ast.Expr, j int, st flowState, flow flowTo) (use, result memUse) {
	t := b.t
	fn := t.callee(c)
	if fn == nil {
		return b.funcUse(c.Fun, j, len(c.Args), st, flow), 0
	}
	fn = fn.Origin()
	recv := fn.Type().(*types.Signature).Recv()
	if fn.Pkg() == nil {
		return t.namedUse(fn.Name(), 0) & (usedLost | usedLater), 0 // err.Error()
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		if recv != nil && types.IsInterface(recv.Type()) {
			use = b.dynamicUse(c, fn, j)
		} else {
			use = t.paramUse(fn, j)
			if use&usedDynamic != 0 && fn.Pkg() != t.pkg {
				return use&^bothKinds | t.importedDynamic(c), use & bothKinds
			}
		}
		// An opaque part of the parameter holds the memory of e, if e is not a
		// parameter with the same type.
		if use&opaqueResult != 0 {
			use |= bothKinds
		}
		if use&opaqueWrite != 0 && !(st.direct && types.Identical(t.typeOf(e), paramType(fn, c, j))) {
			use |= usedLost
		}
		use &^= opaqueResult
		if !st.whole {
			use &^= usedAppend
		}
		if use&usedCalls != 0 {
			use |= t.methodUses(t.typeOf(e), true)
		}
		if use&usedGiven != 0 {
			use &^= usedGiven
			for _, a := range recvArgs(t, c) {
				if hiding(t.typeOf(a), func() bool { return false }) {
					use |= b.funcUse(a, -1, 0, st, flow)
				}
			}
		}
		return use &^ bothKinds, use & bothKinds
	}
	if t.runsLater(fn) {
		return usedWrite | usedLater, 0
	}
	if use = b.callsBack(c, e, st, flow); use&usedKeep != 0 {
		return use, 0
	}
	result = t.stdResults(c, fn, e)
	if b.leaks(c, fn, e) {
		return use | usedLost, result
	}
	if t.otherModule(fn.Pkg()) {
		// What it does with the argument is not known. It can put it in another
		// argument that has a place for it.
		for _, a := range recvArgs(t, c) {
			if a != e && t.canStore(t.typeOf(a), t.typeOf(e), false) {
				use |= b.sink(a, st, flow)
			}
		}
		return use | usedWrite, result
	}
	if t.takesInterface(c) && t.holdsInterface(t.typeOf(e)) {
		use |= usedCalls // the caller can know the type of the value
	}
	r, ok := stdReadsOf(fn)
	if !ok && t.keepsArgs(fn) {
		// It can keep the argument in each other one.
		for _, a := range recvArgs(t, c) {
			if a != e && t.canStore(t.typeOf(a), t.typeOf(e), true) {
				use |= b.sink(a, st, flow)
			}
		}
		return use | usedWrite, result
	}
	if (len(r.calls) > 0 || recv != nil && types.IsInterface(recv.Type())) && t.takesCode(t.funcObj(b.fd).Type().(*types.Signature)) {
		use |= usedCalls // a method that only the caller sees can get the memory
	}
	for _, m := range r.calls {
		use |= inError(t.namedUse(m, 1)) & (usedLost | usedLater) // a method of the program gets the memory
	}
	if recv != nil && types.IsInterface(recv.Type()) {
		use |= t.namedUse(fn.Name(), j) & (usedLost | usedLater) // io.Writer.Write of a type of the program
	}
	switch {
	case use&usedKeep != 0:
		return use, 0
	case ok && (j < r.from || r.to > 0 && j >= r.to):
		return use | usedWrite, result
	case ok && j == 0 && recv != nil && types.IsInterface(recv.Type()):
		return use | usedWrite, result // what the method does with its value is not known
	case fn.FullName() == "errors.As" && j == 0:
		return use | b.sink(c.Args[1], st, flow), result
	case fn.FullName() == "fmt.Errorf":
		if wrapped(t.typeOf(e), c.Ellipsis.IsValid()) {
			return use, bothKinds
		}
		return use, 0
	case ok && r.elems && st.direct && b.elemsOpaque(e):
		return use, result | opaqueResult
	case ok && (r.alias || r.elems && b.keepsIn(paramType(fn, c, j), e)):
		return use, result
	case ok:
		return use, 0
	case strings.HasPrefix(fn.Name(), "Append") || recv != nil && fn.Name() == "Sum":
		if st.whole && (recv == nil && j == 0 || recv != nil && j == 1) {
			use |= usedAppend
		}
		return use | usedWrite, result
	case !t.modelsCall(c):
		return use | usedWrite, result
	}
	written := t.inoutArgs(c)
	for _, a := range written {
		if a.Pos() <= e.Pos() && e.End() <= a.End() {
			return use | usedWrite, result
		}
	}
	if len(written) > 0 && b.keepsIn(paramType(fn, c, j), e) {
		// What it writes can keep e (sync.Map.Store), or the elements of e.
		for _, a := range written {
			if t.canStore(t.typeOf(a), t.typeOf(e), true) {
				use |= b.sink(a, st, flow)
			}
		}
	}
	return use, result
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
		return usedLost
	}
	n, ok := types.Unalias(t.typeOf(sel.X)).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || t.opensMethod(fn) {
		return usedLost
	}
	if _, ok := b.paramIndex(sel.X); !ok {
		return usedLost
	}
	for _, id := range b.uses[t.info.Uses[ast.Unparen(sel.X).(*ast.Ident)].(*types.Var)] {
		if b.assigned(id) {
			return usedLost
		}
	}
	return usedDynamic | t.namedUse(fn.Name(), j)
}

// importedDynamic gives the use of an argument of the call c of a function of
// another package that gives the argument to a method of an interface value
// (usedDynamic). This package can give it a value with any of its methods, or
// a value of the library whose methods go2lean does not know.
func (t *translator) importedDynamic(c *ast.CallExpr) memUse {
	for _, a := range recvArgs(t, c) {
		n, ok := types.Unalias(t.typeOf(a)).(*types.Named)
		if p, isPtr := types.Unalias(t.typeOf(a)).(*types.Pointer); isPtr {
			n, ok = types.Unalias(p.Elem()).(*types.Named)
		}
		if ok && (n.Obj().Pkg() != t.pkg && !t.isDep(n.Obj().Pkg()) || t.embeds(n)) || t.holdsInterface(t.typeOf(a)) {
			return usedLost
		}
	}
	use := usedWrite
	for _, m := range t.allMethods() {
		for i := range allParams(m.Type().(*types.Signature)) {
			use |= t.paramUse(m, i) & (usedKeep | usedLater)
			if t.paramUse(m, i)&usedGiven != 0 {
				use |= usedLost
			}
		}
	}
	return use
}

// namedUse gives what the methods with the name in the program that this
// package sees can do with their argument j.
func (t *translator) namedUse(name string, j int) (use memUse) {
	for _, m := range t.namedMethods(name) {
		use |= t.paramUse(m, j)
	}
	return use
}

// namedMethods gives the methods with the name of the types of the program that
// this package sees.
func (t *translator) namedMethods(name string) []*types.Func {
	if t.methodsNamed == nil {
		t.methodsNamed = map[string][]*types.Func{}
		for _, p := range append(t.programImports(), t.pkg) {
			for _, n := range p.Scope().Names() {
				ty, ok := types.Unalias(p.Scope().Lookup(n).Type()).(*types.Named)
				if !ok || types.IsInterface(ty) {
					continue
				}
				for i := 0; i < ty.NumMethods(); i++ {
					m := ty.Method(i)
					t.methodsNamed[m.Name()] = append(t.methodsNamed[m.Name()], m)
				}
			}
		}
	}
	return t.methodsNamed[name]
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

// readsAll tells if the function fn of the standard library only reads each of
// its arguments, and gives none back.
func (t *translator) readsAll(fn *types.Func) bool {
	r, ok := stdReadsOf(fn)
	return ok && !r.alias && !r.elems && r.from == 0 && r.to == 0 && r.calls == nil && fn.Name() != "Errorf"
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

// elemsOpaque tells if the memory in the elements of the slice e is only in
// opaque values.
func (b *bodyFlow) elemsOpaque(e ast.Expr) bool {
	s, ok := b.t.typeOf(e).Underlying().(*types.Slice)
	return ok && opaque(s.Elem())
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
	if fn == nil {
		return false // a method expression: json.RawMessage.MarshalJSON(m)
	}
	m, ok := t.stdModel(fn)
	return ok && !m.sortIface
}

// callsBack gives what the code of the program that the call c of a function of
// another module or of the standard library can run does with the memory of
// its argument e: a function argument gets an element of e, or the library
// calls a method of a value in e (fmt.Sprint calls String).
func (b *bodyFlow) callsBack(c *ast.CallExpr, e ast.Expr, st flowState, flow flowTo) (use memUse) {
	t := b.t
	for _, a := range c.Args {
		if s, ok := t.typeOf(a).Underlying().(*types.Signature); ok && a != e {
			for i := 0; i < s.Params().Len(); i++ {
				if holdsVisible(s.Params().At(i).Type()) {
					use |= b.funcUse(a, -1, 0, st, flow)
					break
				}
			}
		}
	}
	if t.takesInterface(c) {
		fn := t.callee(c)
		known := t.onlyReads(fn, c) && !t.writesArg(fn, c, e)
		if fn != nil && fn.FullName() == "reflect.ValueOf" {
			// reflect.ValueOf(x).Kind() calls no method of x.
			if up, ok := b.parent[c].(*ast.SelectorExpr); ok {
				m, isFunc := t.info.Uses[up.Sel].(*types.Func)
				if isFunc {
					_, known = stdReadsOf(m)
				}
			}
		}
		use |= t.methodUses(t.typeOf(e), known)
	}
	return use
}

// methodUses gives what the methods of a value in a value of type ty can do
// with their receiver: usedWrite, usedKeep and usedLater. In an interface the
// value can be of each type of the package. With known the library calls only
// the methods of libraryCalls.
func (t *translator) methodUses(ty types.Type, known bool) (use memUse) {
	visit := func(m *types.Func) {
		if !known || libraryCalls[m.Name()] {
			use |= t.paramUse(m, 0) & (usedLost | usedLater)
		}
	}
	t.dynMethods(ty, visit)
	if !t.holdsInterface(ty) {
		return use
	}
	// Each call of the library with an interface asks for all the methods, so
	// the result stays until the uses of one change.
	if all, ok := t.allUses[known]; ok {
		if t.asked != nil {
			t.asked[nil] = true
		}
		return use | all
	}
	own, asked := use, t.asked
	use, t.asked = 0, nil
	for _, m := range t.allMethods() {
		visit(m)
	}
	if t.allUses == nil {
		t.allUses = map[bool]memUse{}
	}
	t.allUses[known] = use
	if t.asked = asked; asked != nil {
		asked[nil] = true
	}
	return own | use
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
