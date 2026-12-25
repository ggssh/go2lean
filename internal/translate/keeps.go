package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Summaries of functions (issue #88, docs/design/shared-memory.md 3.5).
//
// A function keeps a parameter if the memory of the parameter can still be
// reached through another name after the call: the function stores it
// into a field, an element or a map entry that is not in a new local, into
// a variable of the package, into a channel, into a function literal (which
// can live on), into a method value, into a go statement, or gives it to a
// call that keeps it. A result that shares the memory of a parameter is not
// a keep: findResShares gives it.
//
// The summary of a function has three facts:
//
//   - keep: the parameters whose memory (at any depth: the memory behind
//     the slices, maps and pointers in them too) the function can keep;
//   - keepAddr: the pointer parameters whose address the function can keep:
//     the pointer itself, or the address of a field or an element in the
//     memory that it points to (&p.f). A pointer that the function reads
//     from that memory (p.next) is not the address of the memory;
//   - resAddr: for each result, the pointer parameters whose address the
//     result can hold (return p, return &p.f, return W{p: p}).
//
// A call that lends &x or the value receiver x of a method with a pointer
// receiver (lentArg, addrKept) needs keepAddr and resAddr: the call is the
// same in Go and in the model if no name for x is left after the call.
//
// findSummaries is a least fixed point over the calls of the package, as
// findDeepOut and findResShares are. The functions of the other packages of
// the program have it too (depInOut). It is conservative: a function value,
// a method of an interface, a function with no body and a function of the
// standard library with no model keep each argument. A modeled library
// call keeps an argument if it is a method or writes an argument, unless
// the model specifies otherwise. Its result has no address of an argument,
// as sharedArgs says.

// funcSummary is the summary of a function (see findSummaries).
type funcSummary struct {
	keep     map[int]bool
	keepAddr map[int]bool
	resAddr  []map[int]bool
	uses     []memUse // paramUses (trustedbody.go)
}

func newSummary(sig *types.Signature) *funcSummary {
	s := &funcSummary{keep: map[int]bool{}, keepAddr: map[int]bool{}}
	for i := 0; i < sig.Results().Len(); i++ {
		s.resAddr = append(s.resAddr, map[int]bool{})
	}
	return s
}

// findSummaries computes sums for the functions of the package.
func (t *translator) findSummaries() {
	t.sums = map[*types.Func]*funcSummary{}
	var fds []*ast.FuncDecl
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					fds = append(fds, fd)
					t.sums[fn] = newSummary(fn.Type().(*types.Signature))
				}
			}
		}
	}
	flows := map[*ast.FuncDecl]*shareFlow{}
	add := func(dst, src map[int]bool) bool {
		changed := false
		for k := range src {
			if k >= 0 && !dst[k] {
				dst[k] = true
				changed = true
			}
		}
		return changed
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			fn := t.info.Defs[fd.Name].(*types.Func)
			fl := flows[fd]
			if fl == nil {
				fl = t.newShareFlow(fd, fn)
				flows[fd] = fl
			}
			sum := t.sums[fn]
			if add(sum.keep, t.keptBy(fd, fl, false)) {
				changed = true
			}
			if add(sum.keepAddr, t.keptBy(fd, fl, true)) {
				changed = true
			}
			for i, set := range t.resultAddrs(fd, fn, fl) {
				if add(sum.resAddr[i], set) {
					changed = true
				}
			}
		}
	}
}

// summaryOf gives the summary of fn, or nil if it is not known: a function
// value, a method of an interface, a function with no body, or a function
// of the standard library (see stdKeeps).
func (t *translator) summaryOf(fn *types.Func) *funcSummary {
	if fn == nil {
		return nil
	}
	fn = fn.Origin()
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return nil
	}
	switch {
	case fn.Pkg() == t.pkg:
		if t.sums == nil {
			t.findSummaries()
		}
		return t.sums[fn]
	case t.isDep(fn.Pkg()):
		t.depInOut(fn) // analyses the package
		return t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]
	}
	return nil
}

// stdKeeps tells, for a function that has no summary, whether it can keep
// its arguments: a function of the standard library with a model keeps an
// argument if it is a method or it writes an argument, unless its model
// records that it retains none. Any unmodeled function keeps every argument.
// ok is false if fn is not of the standard library.
func (t *translator) stdKeeps(fn *types.Func) (keeps, ok bool) {
	if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		return true, false
	}
	m, ok := t.stdModel(fn)
	if !ok {
		return true, true
	}
	if m.noKeep {
		return false, true
	}
	sig := fn.Type().(*types.Signature)
	return sig.Recv() != nil || len(m.inout) > 0, true
}

// keeps tells whether the function fn can keep the memory of its parameter
// i (the receiver is 0) after the call.
func (t *translator) keeps(fn *types.Func, i int) bool {
	if s := t.summaryOf(fn); s != nil {
		return s.keep[i]
	}
	k, _ := t.stdKeeps(fn)
	return k
}

// keepsAddr tells whether the function fn can keep the address that its
// pointer parameter i holds.
func (t *translator) keepsAddr(fn *types.Func, i int) bool {
	if s := t.summaryOf(fn); s != nil {
		return s.keepAddr[i]
	}
	k, _ := t.stdKeeps(fn)
	return k
}

// resultAddr tells whether the result res of the call c can hold the
// address that its argument j holds (the receiver is 0): resAddr for a
// function of the program, no for a function of the standard library (as
// sharedArgs), and yes for a function value or a method of an interface.
func (t *translator) resultAddr(fn *types.Func, res, j int) bool {
	if s := t.summaryOf(fn); s != nil {
		if res >= len(s.resAddr) {
			return false
		}
		sig := fn.Type().(*types.Signature)
		if n := len(allParams(sig)); sig.Variadic() && j >= n-1 {
			j = n - 1
		}
		return s.resAddr[res][j]
	}
	_, std := t.stdKeeps(fn)
	return !std
}

// callArgs gives the function that the call c calls (nil if it is not
// known), its arguments with the receiver first, and whether Go takes the
// address of the receiver (a method with a pointer receiver on a value).
func (t *translator) callArgs(c *ast.CallExpr) (*types.Func, []ast.Expr, bool) {
	args := c.Args
	fn := t.callee(c)
	addrRecv := false
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
			if len(s.Index()) > 1 {
				fn = nil // a promoted method: the receiver is a field
			}
			if sig, ok := s.Obj().Type().(*types.Signature); ok && sig.Recv() != nil {
				_, wantPtr := sig.Recv().Type().Underlying().(*types.Pointer)
				addrRecv = wantPtr && !t.isPointer(sel.X)
			}
		}
	}
	return fn, args, addrRecv
}

// addrOf adds to out the pointer parameters whose address the value of e
// (the result res of a call) can hold: the parameter itself, a copy of it,
// &p.f, a literal or a function literal with one in it, or the result of
// a call that gives one back (resAddr). A value read from the memory of a
// parameter (p.next) holds no address of it; a value read from a local
// holds what the local holds.
func (fl *shareFlow) addrOf(e ast.Expr, res int, out map[int]bool, busy map[*types.Var]bool) {
	t := fl.t
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, _ := t.info.Uses[x].(*types.Var)
		if v == nil {
			v, _ = t.info.Defs[x].(*types.Var)
		}
		fl.addrOfVar(v, out, busy)
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return
		}
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
			fl.addrOf(x.X, 0, out, busy)
			return
		}
		fl.blockAddr(x.X, out, busy)
	case *ast.SelectorExpr:
		if s, ok := t.info.Selections[x]; ok && s.Kind() == types.MethodVal {
			// A method value holds its receiver, or its address.
			if sig, ok := s.Obj().Type().(*types.Signature); ok && sig.Recv() != nil {
				if _, ptr := sig.Recv().Type().Underlying().(*types.Pointer); ptr && !t.isPointer(x.X) {
					fl.blockAddr(x.X, out, busy)
					return
				}
			}
			fl.addrOf(x.X, 0, out, busy)
			return
		}
		fl.loadAddr(x, out, busy)
	case *ast.IndexExpr, *ast.StarExpr:
		fl.loadAddr(x, out, busy)
	case *ast.SliceExpr:
		switch t.typeOf(x.X).Underlying().(type) {
		case *types.Array:
			fl.blockAddr(x.X, out, busy)
		case *types.Pointer, *types.Slice:
			fl.addrOf(x.X, 0, out, busy)
		}
	case *ast.TypeAssertExpr:
		fl.addrOf(x.X, 0, out, busy)
	case *ast.CompositeLit:
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				fl.addrOf(kv.Key, 0, out, busy) // a key of a map
				el = kv.Value
			}
			fl.addrOf(el, 0, out, busy)
		}
	case *ast.FuncLit:
		ast.Inspect(x.Body, func(m ast.Node) bool {
			if id, ok := m.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && (v.Pos() < x.Pos() || v.Pos() >= x.End()) {
					fl.addrOfVar(v, out, busy)
				}
			}
			return true
		})
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			if len(x.Args) == 1 {
				fl.addrOf(x.Args[0], 0, out, busy)
			}
			return
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				if b.Name() == "append" {
					for _, a := range x.Args {
						fl.addrOf(a, 0, out, busy)
					}
				}
				return
			}
		}
		fn, args, addrRecv := t.callArgs(x)
		for j, a := range args {
			if fn == nil || t.resultAddr(fn, res, j) {
				if j == 0 && addrRecv {
					fl.blockAddr(a, out, busy)
				} else {
					fl.addrOf(a, 0, out, busy)
				}
			}
		}
		if fn == nil {
			// A function value: what it holds.
			fl.addrOf(x.Fun, 0, out, busy)
		}
	}
}

func (fl *shareFlow) addrOfVar(v *types.Var, out map[int]bool, busy map[*types.Var]bool) {
	if v == nil || busy[v] || isGlobalVar(v) {
		return
	}
	if k, ok := fl.index[v]; ok {
		if _, ptr := v.Type().Underlying().(*types.Pointer); ptr {
			out[k] = true
		}
	}
	busy[v] = true
	for _, s := range fl.srcs[v] {
		fl.addrOf(s.e, s.res, out, busy)
	}
}

// loadAddr: a value read from the place e. From the memory of a parameter
// it holds no address of a parameter; from a local it holds what the
// local holds.
func (fl *shareFlow) loadAddr(e ast.Expr, out map[int]bool, busy map[*types.Var]bool) {
	id, _ := fl.t.placeRoot(e)
	if id == nil {
		// A place in the result of a call.
		var root ast.Expr = e
		for {
			switch x := ast.Unparen(root).(type) {
			case *ast.SelectorExpr:
				root = x.X
				continue
			case *ast.IndexExpr:
				root = x.X
				continue
			case *ast.StarExpr:
				root = x.X
				continue
			}
			break
		}
		fl.addrOf(root, 0, out, busy)
		return
	}
	if v := fl.obj(id); v != nil && fl.local(v) {
		fl.addrOfVar(v, out, busy)
	}
}

// blockAddr adds the pointer parameters whose memory holds the place x:
// &x is an address in it.
func (fl *shareFlow) blockAddr(x ast.Expr, out map[int]bool, busy map[*types.Var]bool) {
	t := fl.t
	switch y := ast.Unparen(x).(type) {
	case *ast.SelectorExpr:
		if s, ok := t.info.Selections[y]; !ok || s.Kind() != types.FieldVal {
			return // a variable of another package
		}
		if t.isPointer(y.X) {
			fl.addrOf(y.X, 0, out, busy)
			return
		}
		fl.blockAddr(y.X, out, busy)
	case *ast.IndexExpr:
		switch t.typeOf(y.X).Underlying().(type) {
		case *types.Array:
			fl.blockAddr(y.X, out, busy)
		default:
			fl.addrOf(y.X, 0, out, busy)
		}
	case *ast.StarExpr:
		fl.addrOf(y.X, 0, out, busy)
	case *ast.CompositeLit:
		fl.addrOf(y, 0, out, busy)
	}
}

// resultAddrs gives, for each result of fd, the pointer parameters whose
// address a return can give.
func (t *translator) resultAddrs(fd *ast.FuncDecl, fn *types.Func, fl *shareFlow) []map[int]bool {
	sig := fn.Type().(*types.Signature)
	nres := sig.Results().Len()
	out := make([]map[int]bool, nres)
	for i := range out {
		out[i] = map[int]bool{}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			if len(n.Results) == nres {
				for i, r := range n.Results {
					fl.addrOf(r, 0, out[i], map[*types.Var]bool{})
				}
			} else if len(n.Results) == 1 {
				for i := 0; i < nres; i++ {
					fl.addrOf(n.Results[0], i, out[i], map[*types.Var]bool{})
				}
			}
		}
		return true
	})
	// The named results, for a bare return.
	k := 0
	if fd.Type.Results != nil {
		for _, f := range fd.Type.Results.List {
			if len(f.Names) == 0 {
				k++
			}
			for _, id := range f.Names {
				fl.addrOf(id, 0, out[k], map[*types.Var]bool{})
				k++
			}
		}
	}
	return out
}

// keptBy gives the parameters that the body of fd keeps (see
// findSummaries), with the summaries of its callees as they are now: their
// memory, or with addr their address.
func (t *translator) keptBy(fd *ast.FuncDecl, fl *shareFlow, addr bool) map[int]bool {
	out := map[int]bool{}
	sinkRes := func(e ast.Expr, res int) {
		if addr {
			fl.addrOf(e, res, out, map[*types.Var]bool{})
		} else {
			fl.shares(e, res, out, map[*types.Var]bool{})
		}
	}
	sink := func(e ast.Expr) { sinkRes(e, 0) }
	sinkVar := func(v *types.Var) {
		if addr {
			fl.addrOfVar(v, out, map[*types.Var]bool{})
		} else {
			fl.sharesVar(v, out, map[*types.Var]bool{})
		}
	}
	// store records the value of r (the result res of r) that goes into
	// the place l.
	store := func(l, r ast.Expr, res int) {
		// The keys of the maps on the path are stored too.
		for p := ast.Unparen(l); ; {
			switch x := p.(type) {
			case *ast.IndexExpr:
				if _, isMap := t.typeOf(x.X).Underlying().(*types.Map); isMap {
					sink(x.Index)
				}
				p = ast.Unparen(x.X)
				continue
			case *ast.SelectorExpr:
				p = ast.Unparen(x.X)
				continue
			case *ast.StarExpr:
				p = ast.Unparen(x.X)
				continue
			}
			break
		}
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if v := fl.obj(id); v != nil && isGlobalVar(v) {
				sinkRes(r, res) // a variable of the package
			}
			return // a local or a parameter: the flow follows it
		}
		id, _ := t.placeRoot(l)
		var v *types.Var
		if id != nil {
			v = fl.obj(id)
		}
		if v != nil && !isGlobalVar(v) && t.levels(l) == 0 {
			// A field or an element of a struct or an array value of the
			// function: the flow follows it (newShareFlow).
			return
		}
		sinkRes(r, res)
	}
	// captured gives to sinkVar each variable around n that n uses.
	captured := func(n ast.Node, lo, hi token.Pos) {
		ast.Inspect(n, func(m ast.Node) bool {
			if id, ok := m.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && (v.Pos() < lo || v.Pos() >= hi) {
					sinkVar(v)
				}
			}
			return true
		})
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			// A function literal can live on: each variable that it
			// uses from around it is kept.
			captured(n.Body, n.Pos(), n.End())
			return false
		case *ast.GoStmt:
			// The goroutine can use its arguments after the call.
			captured(n.Call, n.Pos(), n.Pos())
			ast.Inspect(n.Call, func(m ast.Node) bool {
				if u, ok := m.(*ast.UnaryExpr); ok && u.Op == token.AND {
					sink(u)
				}
				return true
			})
		case *ast.AssignStmt:
			if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
				return true // x += y: a number or a string
			}
			for i, l := range n.Lhs {
				if len(n.Lhs) == len(n.Rhs) {
					store(l, n.Rhs[i], 0)
				} else if len(n.Rhs) == 1 {
					store(l, n.Rhs[0], i)
				}
			}
		case *ast.SendStmt:
			sink(n.Value)
		case *ast.SelectorExpr:
			// A method value (f := x.M) keeps its receiver.
			if s, ok := t.info.Selections[n]; ok && s.Kind() == types.MethodVal {
				if call, ok := fl.parentCall(fd.Body, n); !ok || ast.Unparen(call.Fun) != n {
					sink(n)
				}
			}
		case *ast.CallExpr:
			t.keptByCall(n, fl, addr, sink)
		}
		return true
	})
	return out
}

// parentCall gives the call whose function is sel, if there is one.
func (fl *shareFlow) parentCall(body *ast.BlockStmt, sel *ast.SelectorExpr) (*ast.CallExpr, bool) {
	if fl.calls == nil {
		fl.calls = map[ast.Expr]*ast.CallExpr{}
		ast.Inspect(body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				fl.calls[ast.Unparen(c.Fun)] = c
			}
			return true
		})
	}
	c, ok := fl.calls[sel]
	return c, ok
}

// keptByCall gives to sink each argument of the call c that the callee can
// keep: its memory, or with addr its address.
func (t *translator) keptByCall(c *ast.CallExpr, fl *shareFlow, addr bool, sink func(ast.Expr)) {
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		return // a conversion: the flow follows it
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch b.Name() {
			case "copy":
				// copy(dst, src) stores the elements of src in dst.
				if len(c.Args) == 2 {
					sink(c.Args[1])
				}
			case "panic":
				// recover can give the value to a deferred function.
				for _, a := range c.Args {
					sink(a)
				}
			}
			return
		}
	}
	fn, args, addrRecv := t.callArgs(c)
	var sig *types.Signature
	if fn != nil {
		sig = fn.Type().(*types.Signature)
	}
	for j, a := range args {
		k := j
		if sig != nil && sig.Variadic() && k >= len(allParams(sig))-1 {
			k = len(allParams(sig)) - 1
		}
		kept := fn == nil
		if !kept && addr {
			kept = t.keepsAddr(fn, k)
		} else if !kept {
			kept = t.keeps(fn, k)
		}
		if !kept {
			continue
		}
		if j == 0 && addrRecv && addr {
			// x.M() with a pointer receiver: M gets &x.
			sink(&ast.UnaryExpr{Op: token.AND, X: a, OpPos: a.Pos()})
			continue
		}
		sink(a)
	}
}

// resultDropped tells whether the program reads only the length of the result of
// the call, or whether it is nil: the result has no name, so it is no second name
// for the memory of an argument.
func (f *funcCtx) resultDropped(call *ast.CallExpr) bool {
	t := f.t
	switch p := f.parentOf(call).(type) {
	case *ast.CallExpr:
		id, ok := ast.Unparen(p.Fun).(*ast.Ident)
		if !ok {
			return false
		}
		b, ok := t.info.Uses[id].(*types.Builtin)
		return ok && b.Name() == "len"
	case *ast.BinaryExpr:
		return (p.Op == token.EQL || p.Op == token.NEQ) && (t.info.Types[p.X].IsNil() || t.info.Types[p.Y].IsNil())
	}
	return false
}

// lentArg tells whether e, an argument &x of a call or the value receiver
// x of a method with a pointer receiver, is lent to a call that only reads
// it: the callee does not write it (else it is a borrow, borrow.go), does
// not keep it, and gives no result that shares its memory. Then the
// pointer has no other name after the call, and the model gives the callee
// the value (some x). If it is not, lentArg gives the rule that would
// accept the use.
func (f *funcCtx) lentArg(e ast.Expr) (bool, string) {
	t := f.t
	e = ast.Unparen(e)
	call := f.callOfArg(e)
	if call == nil {
		return false, RuleSummary
	}
	switch f.parentOf(call).(type) {
	case *ast.GoStmt, *ast.DeferStmt:
		// The callee reads the memory later, after other writes.
		return false, RuleHeap
	}
	fn := t.calledFunc(call)
	if fn == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
		return false, RuleSummary // no summary of the callee
	}
	sig := fn.Type().(*types.Signature)
	if sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return false, RuleSummary
	}
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && sig.Recv() != nil {
		if s, ok := t.info.Selections[sel]; !ok || s.Kind() != types.MethodVal || len(s.Index()) > 1 {
			return false, RuleSummary // a promoted method
		}
		args = append([]ast.Expr{sel.X}, args...)
	}
	j := -1
	for k, a := range args {
		if ast.Unparen(a) == e {
			j = k
		}
	}
	params := allParams(sig)
	if j < 0 || j >= len(params) || sig.Variadic() && j >= len(params)-1 {
		return false, RuleSummary
	}
	// The parameter is a pointer, not an interface or a type parameter.
	if _, ok := params[j].Type().(*types.Pointer); !ok {
		return false, RuleSummary
	}
	for _, k := range t.inoutOf(fn) {
		if k == j {
			return false, RuleSummary // a borrow that borrowOf rejects
		}
	}
	if t.keepsAddr(fn, j) {
		return false, RuleHeap // the pointer lives on
	}
	if !f.resultDropped(call) && t.resultHolds(call, fn, j) {
		return false, RuleHeap // the result is a second name
	}
	// The place: a local or a parameter, through fields, elements and
	// pointers, with no call.
	x := e
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = u.X
	}
	if hasCall(t.info, x) {
		return false, RuleUnclassified
	}
	for p := ast.Unparen(x); ; {
		switch y := p.(type) {
		case *ast.Ident:
			v, ok := t.info.Uses[y].(*types.Var)
			if !ok || isGlobalVar(v) || !f.isLocalVar(v) && !f.isParamVar(v) {
				return false, RuleHeap // a variable of the package
			}
			return true, ""
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[y]; !ok || s.Kind() != types.FieldVal {
				return false, RuleHeap
			}
			p = ast.Unparen(y.X)
		case *ast.IndexExpr:
			switch t.typeOf(y.X).Underlying().(type) {
			case *types.Slice, *types.Array:
			default:
				return false, RuleUnclassified // not addressable
			}
			p = ast.Unparen(y.X)
		case *ast.StarExpr:
			p = ast.Unparen(y.X)
		default:
			return false, RuleUnclassified
		}
	}
}

// placeResult tells whether r, a result of a return of the function, can
// be accepted as a place of the parameters (issue #88, design 3.5): its
// memory is new or shares only the memory of parameters
// (return l.head, return a[i:], return p). The callers know which
// parameters (findResShares): the result is not new memory there
// (fresh), so a caller that writes through a pointer cannot hold it, and
// the checks of copies (#100, #104) follow it. It is false for a return in
// a function literal, in a function with a defer (which can write after the
// return), and for memory of a variable of the package or memory that the
// flow cannot follow.
func (f *funcCtx) placeResult(r ast.Expr) bool {
	t := f.t
	if f.fd == nil || f.litOf(r) != nil || hasDefer(f.fd.Body) {
		return false
	}
	fn, ok := t.info.Defs[f.fd.Name].(*types.Func)
	if !ok {
		return false
	}
	// An interface result (return p as an error or an any): its models
	// need a new pointer.
	ret, ok := f.parentOf(r).(*ast.ReturnStmt)
	res := fn.Type().(*types.Signature).Results()
	if !ok || len(ret.Results) != res.Len() {
		return false
	}
	for i, x := range ret.Results {
		if ast.Unparen(x) == ast.Unparen(r) && (types.IsInterface(res.At(i).Type()) || types.IsInterface(t.typeOf(r))) {
			return false
		}
	}
	s := f.facts()
	if s.flow == nil {
		s.flow = t.newShareFlow(f.fd, fn)
	}
	out := map[int]bool{}
	s.flow.shares(r, 0, out, map[*types.Var]bool{})
	return !out[-1]
}

// returnedAddr tells whether e, &x in a return, is a move of the local or
// parameter x (issue #88): nothing else can use x after the return, if no
// function literal, defer or go statement uses it. Other pointers to x
// are not kept: a borrow and a lent argument are not kept by the callee,
// and an alias is the place (rewriteAliases).
func (f *funcCtx) returnedAddr(e *ast.UnaryExpr) bool {
	t := f.t
	if _, ok := f.parentOf(e).(*ast.ReturnStmt); !ok || e.Op != token.AND {
		return false
	}
	if hasCall(t.info, e.X) || !f.placeResult(e) {
		return false
	}
	x := f.rootVar(e.X)
	if x == nil || isGlobalVar(x) || !f.isLocalVar(x) && !f.isParamVar(x) {
		return false
	}
	if f.isParamVar(x) && isRefType(x.Type()) {
		// &p.f with a pointer p is a place of the parameter: the flow
		// gives it. &a with a slice parameter a is a pointer to the copy.
		if _, ptr := x.Type().Underlying().(*types.Pointer); !ptr {
			return false
		}
	}
	// The path to the place: fields, elements of slices and arrays, and
	// pointers.
	for p := ast.Unparen(e.X); ; {
		switch y := p.(type) {
		case *ast.Ident:
			goto path
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[y]; !ok || s.Kind() != types.FieldVal {
				return false
			}
			p = ast.Unparen(y.X)
		case *ast.IndexExpr:
			switch t.typeOf(y.X).Underlying().(type) {
			case *types.Slice, *types.Array:
			default:
				return false
			}
			p = ast.Unparen(y.X)
		case *ast.StarExpr:
			p = ast.Unparen(y.X)
		default:
			return false
		}
	}
path:
	bad := false
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.DeferStmt, *ast.GoStmt:
			ast.Inspect(n, func(m ast.Node) bool {
				if id, ok := m.(*ast.Ident); ok && t.info.Uses[id] == x {
					bad = true
				}
				return true
			})
			return false
		}
		return true
	})
	return !bad
}

// paramView tells whether se, a part of a slice in a return, is a part of
// a parameter that placeResult accepts (return a[i:], return t.items[:n]).
func (f *funcCtx) paramView(se *ast.SliceExpr) bool {
	t := f.t
	if _, ok := f.parentOf(se).(*ast.ReturnStmt); !ok {
		return false
	}
	if _, ok := t.typeOf(se.X).Underlying().(*types.Slice); !ok {
		return false
	}
	if hasCall(t.info, se.X) {
		return false
	}
	r := f.rootVar(se.X)
	return r != nil && f.isParamVar(r) && f.placeResult(se)
}

// addrKept gives why the pointer argument a of call (&x, or the value
// receiver of a method with a pointer receiver) can live on after the
// call, or "": the callee keeps the parameter, or a result can share its
// memory. A function of the standard library with a model does not keep
// an argument that it writes.
func (f *funcCtx) addrKept(call *ast.CallExpr, a ast.Expr) string {
	t := f.t
	fn := t.calledFunc(call)
	if fn == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
		return ""
	}
	sig := fn.Type().(*types.Signature)
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && sig.Recv() != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	for j, x := range args {
		if t.inoutArg(x) != a && ast.Unparen(x) != ast.Unparen(a) {
			continue
		}
		if t.keepsAddr(fn, j) {
			return "a pointer to a place that the function keeps: in Go the place has two names after the call, and the model writes the value back to the place"
		}
		if t.resultHolds(call, fn, j) && !f.sharesElems(fn, j, a) {
			return "a pointer to a place that a result of the function can hold: in Go the result is a second name for the place, and the model gives a copy"
		}
	}
	return ""
}

// sharesElems tells whether the results of fn can share only the elements of
// the slice at the place &x that its pointer parameter j points to, and not
// hold the place: x is a []E, and E holds no memory. Then the result is a
// second name for the elements, as for r := x[i:], and the checks of copies
// follow it: the call gives it the memory of x (findResShares).
func (f *funcCtx) sharesElems(fn *types.Func, j int, a ast.Expr) bool {
	t := f.t
	res := fn.Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		if t.resultAddr(fn, i, j) {
			return false
		}
	}
	u, ok := ast.Unparen(a).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return false
	}
	st, ok := t.typeOf(u.X).Underlying().(*types.Slice)
	return ok && !mayHold(st.Elem())
}

// callKeeps tells whether the call can keep its argument e (a value given to
// a parameter, or the receiver), or give it back in a result: the callee
// keeps the parameter (findKeeps), a result can share its memory
// (findResShares), or the callee is not known.
func (t *translator) callKeeps(call *ast.CallExpr, e ast.Expr) bool {
	fn := t.callee(call)
	if fn == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
		return true
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return true
	}
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			if len(s.Index()) > 1 {
				return true // a promoted method
			}
			args = append([]ast.Expr{sel.X}, args...)
		}
	}
	nparams := len(allParams(sig))
	for j, a := range args {
		if ast.Unparen(a) != ast.Unparen(e) {
			continue
		}
		k := j
		if sig.Variadic() && k >= nparams-1 {
			return true
		}
		if t.keeps(fn, k) {
			return true
		}
		for res := 0; res < sig.Results().Len(); res++ {
			if _, set := t.sharedArgs(call, res); set[k] || set[-1] {
				return true
			}
		}
		return false
	}
	return true
}

// checkFuncResult rejects a function value that the call c gives, and that
// holds the memory of an argument (issue #88): func(p *K) func() int {
// return func() int { return p.x } }. In Go the function reads the memory
// when it is called, after the writes of the caller; the model has the
// value when the function value is made. A call of the result at once
// (h(p)(), h(p).M()), a call whose result is not used, and a return of the
// result (the caller checks it) are not such uses.
func (f *funcCtx) checkFuncResult(c *ast.CallExpr) {
	t := f.t
	if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
		return
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if _, ok := t.info.Uses[id].(*types.Builtin); ok {
			return // append: the checks of copies follow it
		}
	}
	switch p := f.parentOf(c).(type) {
	case *ast.CallExpr:
		if ast.Unparen(p.Fun) == c {
			return
		}
	case *ast.SelectorExpr:
		// f().M(): the method is called at once.
		if call, ok := f.parentOf(p).(*ast.CallExpr); ok && ast.Unparen(call.Fun) == p {
			return
		}
	case *ast.ExprStmt:
		return // the result is not used
	case *ast.ReturnStmt:
		// The caller knows that the result shares the memory
		// (findResShares), and checks it.
		if f.litOf(c) == nil {
			return
		}
	}
	var tys []types.Type
	switch ty := t.typeOf(c).(type) {
	case nil:
		return
	case *types.Tuple:
		for i := 0; i < ty.Len(); i++ {
			tys = append(tys, ty.At(i).Type())
		}
	default:
		tys = append(tys, ty)
	}
	for i, ty := range tys {
		if holdsFunc(ty) && t.resultSharesN(c, i) {
			t.unsupportedShared(c, "a function value that a call gives and that holds the memory of an argument: in Go the function reads the memory when it is called, and the model reads it when the function value is made", RuleHeap)
			return
		}
	}
}

// holdsFunc tells whether a value of type ty holds a function value.
func holdsFunc(ty types.Type) bool {
	return holdsFuncN(ty, 8)
}

func holdsFuncN(ty types.Type, depth int) bool {
	if depth == 0 {
		return false
	}
	if _, ok := sysType(ty); ok {
		// A type of the library with a model (sync.Map, time.Time, …): the
		// model holds no function value, whatever the fields of Go are.
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Signature:
		return true
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsFuncN(u.Field(i).Type(), depth-1) {
				return true
			}
		}
	case *types.Array:
		return holdsFuncN(u.Elem(), depth-1)
	case *types.Slice:
		return holdsFuncN(u.Elem(), depth-1)
	case *types.Map:
		return holdsFuncN(u.Elem(), depth-1)
	}
	return false
}

// resultHolds tells whether a result of the call of fn can hold the address
// that its pointer argument j holds (resAddr), or can share the memory past
// it (findResShares): then the result is a second name for the memory of
// the argument. A result of an interface type is not followed (no write
// goes through an interface value).
func (t *translator) resultHolds(call *ast.CallExpr, fn *types.Func, j int) bool {
	res := fn.Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		if t.resultAddr(fn, i, j) {
			return true
		}
		if ty := res.At(i).Type(); types.IsInterface(ty) || !mayHold(ty) {
			continue
		}
		if _, set := t.sharedArgs(call, i); set[j] || set[-1] {
			return true
		}
	}
	return false
}
