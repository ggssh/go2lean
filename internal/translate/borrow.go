package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Borrows (issue #85, docs/design/shared-memory.md 3.3): a call that writes
// a slice or pointer argument can take a place as the argument, not only a
// variable: a field (fill(s.items)), an element (fill(a[i])), a part of a
// slice (sort.Ints(a[:k])) and the address of a place (parse(&cfg)). The
// model of memory does not change: the call gets the value at the place, and
// the final value goes back to the place after the call.
//
// This is the same as Go when nothing else uses the memory during the call.
// The translator checks that no two arguments of the call overlap where one
// of them is written (checkOverlap), and that the indexes of the places do
// not read a variable that the call writes.

// borrow is an argument of a call that the callee writes, when the argument
// is not a variable.
type borrow struct {
	// place is the place that the call writes: the argument with no &, or
	// the slice that a part is cut from.
	place ast.Expr
	// addr: the argument is &place, or place is the value receiver of a
	// method with a pointer receiver (Go takes its address).
	addr bool
	// part is the argument place[lo:hi], or nil.
	part *ast.SliceExpr
	// wholeCopy borrows an entire array behind an owned pointer for copy.
	// If indirect, Go's implicit dereference is part of the place.
	wholeCopy, indirect bool
	// reads are the variables that the indexes and bounds of the place read.
	reads []*types.Var
}

// borrowOf gives the place of the in-out argument a of call, and whether
// the translator can write the final value back to it. It is false for a
// variable with no &, which is not a borrow. Else, if the place is not one
// that the translator can write back, it gives the reason.
func (f *funcCtx) borrowOf(call *ast.CallExpr, a ast.Expr) (borrow, string, bool) {
	t := f.t
	var b borrow
	e := ast.Unparen(a)
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return b, "", false
		}
		b.addr, b.place = true, x.X
	case *ast.SliceExpr:
		if copy, ok := f.ownedPointerArrayCopy(call, x); ok {
			return copy, "", true
		}
		switch t.typeOf(x.X).Underlying().(type) {
		case *types.Slice:
		case *types.Array:
			// A part of a named array, such as uuid[:] (issue #381): a slice
			// of the array shares its memory, so the model takes the part out
			// of the array and splices the final value back, as for a part of
			// a slice. That is the same as Go only if no other slice of the
			// array exists: any other slice expression of an array in a
			// function that writes a slice is rejected (the SliceExpr rule of
			// checkAliasing), and a slice of an array cannot come from the
			// caller. The array must be a variable or a field of one that is
			// held by value: a pointer, or an element of a slice or an
			// array, can have other names.
			if why := f.arrayPartPlace(x.X); why != "" {
				return b, why, false
			}
		case *types.Pointer:
			return b, "a part of an array behind a pointer (another name can reach the array)", false
		default:
			return b, "a part of a string", false
		}
		b.part, b.place = x, x.X
		for _, i := range []ast.Expr{x.Low, x.High, x.Max} {
			if i != nil {
				if !f.addReads(&b, i) {
					return b, "a bound with a call", false
				}
			}
		}
	default:
		b.place = e
	}
	if !b.addr && f.isValueRecv(call, e) {
		b.addr = true
	}
	if _, ok := ast.Unparen(b.place).(*ast.Ident); ok && !b.addr && b.part == nil {
		return b, "", false // a variable: not a borrow
	}
	// shared: the path goes through memory that the root shares, an
	// element of a slice or a value behind a pointer.
	shared := false
	for p := ast.Unparen(b.place); ; {
		switch x := p.(type) {
		case *ast.Ident:
			v, ok := t.info.Uses[x].(*types.Var)
			if !ok || isGlobalVar(v) {
				return b, "a place in a variable of the package", false
			}
			if !f.isLocalVar(v) && !f.isParamVar(v) {
				// A named array result is a fresh value of the call.
				// A borrow of its address can write it back before return.
				_, array := v.Type().Underlying().(*types.Array)
				if !array || !b.addr || !isIdent(b.place) || !f.isNamedResult(v) {
					return b, "a place in a variable of the package", false
				}
			}
			if f.isParamVar(v) && !isRefType(v.Type()) && (shared || !b.addr || mayShare(t.typeOf(b.place))) {
				// func F(s S) { fill(s.items) }: the caller sees the
				// writes, but s is a copy in the model.
				return b, "a place in a parameter that is a struct or an array: the caller sees the writes to its slices and pointers", false
			}
			return b, "", true
		case *ast.SelectorExpr:
			if sel, ok := t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
				return b, "a place in a variable of another package", false
			}
			if t.isPointer(x.X) {
				shared = true
			}
			p = ast.Unparen(x.X)
		case *ast.IndexExpr:
			if _, ok := t.typeOf(x.X).Underlying().(*types.Slice); !ok {
				return b, "an entry of a map or an element of an array", false
			}
			if !f.addReads(&b, x.Index) {
				return b, "an index with a call", false
			}
			shared = true
			p = ast.Unparen(x.X)
		case *ast.StarExpr:
			shared = true
			p = ast.Unparen(x.X)
		default:
			return b, "a place that is not in a variable", false
		}
	}
}

// ownedPointerArrayCopy recognizes copy(p[:], src) and a full slice of an
// array field of *p. The copy has the length of the array it updates, so
// the whole result can go back to the place. Its source cannot rebind the
// pointer between the read and the write-back.
func (f *funcCtx) ownedPointerArrayCopy(call *ast.CallExpr, se *ast.SliceExpr) (borrow, bool) {
	t := f.t
	if !isBuiltinCall(t.info, call, "copy") || len(call.Args) != 2 || ast.Unparen(call.Args[0]) != se ||
		se.Low != nil || se.High != nil || se.Slice3 || hasCall(t.info, call.Args[1]) || f.litOf(se) != nil {
		return borrow{}, false
	}
	switch f.parentOf(call).(type) {
	case *ast.GoStmt, *ast.DeferStmt:
		return borrow{}, false
	}
	placeType := t.typeOf(se.X)
	_, indirect := placeType.Underlying().(*types.Pointer)
	if indirect {
		if !isIdent(se.X) {
			return borrow{}, false
		}
		placeType = placeType.Underlying().(*types.Pointer).Elem()
	}
	if _, ok := placeType.Underlying().(*types.Array); !ok || mayShare(placeType) {
		return borrow{}, false
	}
	root := se.X
	for {
		switch x := ast.Unparen(root).(type) {
		case *ast.SelectorExpr:
			sel := t.info.Selections[x]
			if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
				return borrow{}, false
			}
			if _, ptr := t.typeOf(x.X).Underlying().(*types.Pointer); ptr && !isIdent(x.X) {
				return borrow{}, false
			}
			root = x.X
		case *ast.StarExpr:
			if !isIdent(x.X) {
				return borrow{}, false
			}
			root = x.X
		case *ast.Ident:
			v, ok := t.info.Uses[x].(*types.Var)
			if !ok || isGlobalVar(v) || !f.ownedArrayPointer(v) {
				return borrow{}, false
			}
			return borrow{place: se.X, part: se, wholeCopy: true, indirect: indirect}, true
		default:
			return borrow{}, false
		}
	}
}

// ownedArrayPointer uses the in-out ownership rule for parameters and
// permits locals initialized only with new storage or nil. In particular,
// a local that points into a package variable is not an owner.
func (f *funcCtx) ownedArrayPointer(v *types.Var) bool {
	ptr, ok := v.Type().Underlying().(*types.Pointer)
	if !ok || isSysPtr(v.Type()) || isHeapPtr(v.Type()) || mayShare(ptr.Elem()) {
		return false
	}
	if f.isParamVar(v) {
		return true
	}
	if !f.isLocalVar(v) || f.facts().odd[v] {
		return false
	}
	for _, src := range f.facts().sources[v] {
		switch x := ast.Unparen(src).(type) {
		case *ast.CallExpr:
			if isBuiltinCall(f.t.info, x, "new") {
				continue
			}
		case *ast.UnaryExpr:
			if _, literal := ast.Unparen(x.X).(*ast.CompositeLit); x.Op == token.AND && literal {
				continue
			}
		case *ast.Ident:
			if isNil(f.t.info, src) {
				continue
			}
		}
		return false
	}
	return true
}

// arrayPartPlace checks that the array e, of which a call writes a part, is
// a variable or a field (of fields) of a variable, with no pointer, slice
// element or array element on the way. It gives the reason if not.
func (f *funcCtx) arrayPartPlace(e ast.Expr) string {
	t := f.t
	if mayShare(t.typeOf(e)) {
		return "a part of an array that holds a slice, a pointer or a map (the slices of its elements share memory)"
	}
	for p := ast.Unparen(e); ; {
		switch x := p.(type) {
		case *ast.Ident:
			return ""
		case *ast.SelectorExpr:
			if sel, ok := t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal || sel.Indirect() || t.isPointer(x.X) {
				return "a part of an array in a struct behind a pointer (another name can reach the array)"
			}
			p = ast.Unparen(x.X)
		default:
			return "a part of an array that is an element, or is behind a pointer (another name can reach the array)"
		}
	}
}

// ownedArrayReturn accepts a full slice of a local array or a value
// parameter. The backing storage transfers to the result, with capacity
// equal to length. The array may have been filled through a synchronous
// borrow, but no address or other view of the storage may escape.
func (f *funcCtx) ownedArrayReturn(se *ast.SliceExpr) bool {
	t := f.t
	if !isIdent(se.X) || se.Low != nil || se.High != nil || se.Slice3 {
		return false
	}
	if _, ok := t.typeOf(se.X).Underlying().(*types.Array); !ok || mayShare(t.typeOf(se.X)) {
		return false
	}
	v := f.rootVar(se.X)
	if v == nil || !f.isLocalVar(v) && !f.isParamVar(v) || !f.placeResult(se) {
		return false
	}
	safe := true
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if !safe {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit, *ast.GoStmt:
			safe = !t.usesObj(n, v)
			return false
		case *ast.UnaryExpr:
			safe = x.Op != token.AND || f.rootVar(x.X) != v
		case *ast.SelectorExpr:
			if sel := t.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && f.rootVar(x.X) == v {
				recv := sel.Obj().Type().(*types.Signature).Recv()
				_, ptr := recv.Type().Underlying().(*types.Pointer)
				safe = !ptr
			}
		case *ast.SliceExpr:
			if x != se && f.rootVar(x.X) == v {
				safe = f.ownedArrayBorrow(x)
			}
		}
		return safe
	})
	return safe
}

// ownedArrayBorrow allows the whole array as a write-back argument of a
// synchronous call that has no way to keep it.
func (f *funcCtx) ownedArrayBorrow(se *ast.SliceExpr) bool {
	if !isIdent(se.X) || se.Low != nil || se.High != nil || se.Slice3 || !f.isBorrowArg(se) {
		return false
	}
	call := f.callOfArg(se)
	return isBuiltinCall(f.t.info, call, "copy") || !f.t.callKeeps(call, se)
}

// isRefType: a slice, a pointer or a map, whose memory a call can write for
// the caller (an in-out parameter).
func isRefType(ty types.Type) bool {
	if isHeapPtr(ty) {
		return false // an address of the heap (issue #90)
	}
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Pointer, *types.Map:
		return true
	}
	return false
}

// addReads adds the variables that the index e reads to b. It is false if
// e has a call: the write back evaluates the index again.
func (f *funcCtx) addReads(b *borrow, e ast.Expr) bool {
	if hasCall(f.t.info, e) {
		return false
	}
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := f.t.info.Uses[id].(*types.Var); ok {
				b.reads = append(b.reads, v)
			}
		}
		return true
	})
	return true
}

// isValueRecv tells whether e is the receiver of the method that call calls,
// with a pointer receiver, and e is not a pointer: Go takes the address of e.
func (f *funcCtx) isValueRecv(call *ast.CallExpr, e ast.Expr) bool {
	t := f.t
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || ast.Unparen(sel.X) != e {
		return false
	}
	fn := t.calledFunc(call)
	if fn == nil {
		return false
	}
	recv := fn.Type().(*types.Signature).Recv()
	if recv == nil {
		return false
	}
	_, wantPtr := recv.Type().(*types.Pointer)
	return wantPtr && !t.isPointer(sel.X)
}

// isBorrowArg tells whether e is an argument of a call that writes it, and
// is a place that the translator writes back (a borrow).
func (f *funcCtx) isBorrowArg(e ast.Expr) bool {
	if f.fd == nil {
		return false
	}
	call := f.callOfArg(ast.Unparen(e))
	if call == nil {
		return false
	}
	for _, a := range f.t.inoutArgs(call) {
		if ast.Unparen(a) == ast.Unparen(e) {
			_, _, ok := f.borrowOf(call, a)
			return ok
		}
	}
	return false
}

// callOfArg gives the call that has e as an argument or as the receiver, or
// nil.
func (f *funcCtx) callOfArg(e ast.Expr) *ast.CallExpr {
	switch p := f.parentOf(e).(type) {
	case *ast.CallExpr:
		if ast.Unparen(p.Fun) != e {
			return p
		}
	case *ast.SelectorExpr:
		// The receiver of a method call: x.M() or (&x).M().
		if call, ok := f.parentOf(p).(*ast.CallExpr); ok && ast.Unparen(call.Fun) == p {
			return call
		}
	}
	return nil
}

// isInoutArg tells whether e is an argument (or the receiver) of a call that
// writes it.
func (f *funcCtx) isInoutArg(e ast.Expr) bool {
	if f.fd == nil {
		return false
	}
	e = ast.Unparen(e)
	call := f.callOfArg(e)
	if call == nil {
		return false
	}
	for _, a := range f.t.inoutArgs(call) {
		if ast.Unparen(a) == e {
			return true
		}
	}
	return false
}

// checkBorrows checks the in-out arguments of call that are not variables:
// each must be a place that the translator can write back, and an index of
// one must not read a variable that the call writes, because the write back
// evaluates the index again.
func (f *funcCtx) checkBorrows(call *ast.CallExpr, args []ast.Expr) {
	t := f.t
	for k, a := range args {
		if _, isID := ast.Unparen(a).(*ast.Ident); isID && !f.isValueRecv(call, ast.Unparen(a)) {
			continue
		}
		if t.stateWrite(call) != nil {
			switch ast.Unparen(a).(type) {
			case *ast.SliceExpr, *ast.UnaryExpr:
			default:
				continue // a field of a struct: b.buf.WriteString(s)
			}
		}
		b, why, isBorrow := f.borrowOf(call, a)
		if !isBorrow {
			rule := RuleUnclassified
			if _, isCall := ast.Unparen(a).(*ast.CallExpr); isCall {
				// r.New().Set(x): is the result new, or a place of r?
				rule = RuleSummary
			}
			msg := "a slice argument that the function writes must be a variable"
			if why != "" && why != "a place that is not in a variable" {
				msg = "a slice or pointer argument that the function writes must be a variable, a field, an element or a part of a slice (it is " + why + ")"
			}
			t.unsupportedShared(a, msg, rule)
			continue
		}
		if b.addr {
			// &x, or x.M() with a pointer receiver (issue #88): the callee
			// must not keep the pointer or give it back in a result, since
			// the model writes the value back to x after the call.
			if why := f.addrKept(call, a); why != "" {
				t.unsupportedShared(a, why, RuleHeap)
				continue
			}
		}
		for j, o := range args {
			if j == k {
				continue
			}
			r := f.rootVar(o)
			for _, v := range b.reads {
				if r != nil && v == r {
					t.unsupportedShared(a, fmt.Sprintf("an index of a place argument reads %s, which the call writes", v.Name()), RuleUnclassified)
				}
			}
		}
	}
}

// writeBack gives the final value r of the borrow b back to its place.
func (f *funcCtx) writeBack(b borrow, r string, ind int) {
	v := r
	switch {
	case b.addr:
		// The final value of the pointer, as a contract reads it (p.getD
		// default). As for a pointer variable, this is the value at the
		// pointer that the callee has at its end: a callee that sets its
		// parameter to another pointer is not the same as Go (see
		// docs/subset.md).
		v = fmt.Sprintf("(%s.getD default)", atom(r))
	case b.wholeCopy:
		if b.indirect {
			b.place = &ast.StarExpr{Star: b.place.Pos(), X: b.place}
		}
	case b.part != nil:
		x := atom(f.value(b.place))
		lo, hi := "0", x+".len"
		if b.part.Low != nil {
			lo = atom(f.intIndex(b.part.Low))
		}
		if b.part.High != nil {
			hi = atom(f.intIndex(b.part.High))
		}
		v = fmt.Sprintf("(← %s.splice %s %s %s)", x, lo, hi, atom(r))
	}
	f.assign(b.place, v, ind)
}

// placeSteps gives the root variable of a place and its steps, for the
// overlap check: a field name, "[]" for an index or a part of a slice (any
// two may be the same memory), and no step for * and &, which do not change
// the memory.
func (f *funcCtx) placeSteps(e ast.Expr) (*types.Var, []string) {
	var steps []string
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := f.t.info.Uses[x].(*types.Var)
			for i, j := 0, len(steps)-1; i < j; i, j = i+1, j-1 {
				steps[i], steps[j] = steps[j], steps[i]
			}
			return v, steps
		case *ast.SelectorExpr:
			if sel, ok := f.t.info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
				return nil, nil
			}
			steps = append(steps, x.Sel.Name)
			e = x.X
		case *ast.IndexExpr:
			steps = append(steps, "[]")
			e = x.X
		case *ast.SliceExpr:
			steps = append(steps, "[]")
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil, nil
			}
			e = x.X
		default:
			return nil, nil
		}
	}
}

// overlap tells whether the places a and b can be the same memory: they
// have the same root, and the steps of one are a prefix of the steps of the
// other. Two parts or elements of one slice overlap: the translator does not
// try to show that two parts are disjoint.
func (f *funcCtx) overlap(a, b ast.Expr) bool {
	ra, sa := f.placeSteps(a)
	rb, sb := f.placeSteps(b)
	if ra == nil || ra != rb {
		return false
	}
	n := min(len(sa), len(sb))
	for i := 0; i < n; i++ {
		if sa[i] != sb[i] {
			return false
		}
	}
	return true
}

// mayHold tells whether a value of type ty can hold memory that another
// value has: mayShare, or a function value, which holds the variables that
// it uses (issue #88).
func mayHold(ty types.Type) bool {
	return mayHoldN(ty, 8)
}

func mayHoldN(ty types.Type, depth int) bool {
	if ty == nil || isHeapPtr(ty) {
		return false
	}
	if depth == 0 {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Signature:
		return true
	case *types.Basic, *types.Chan:
		return false
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if mayHoldN(u.Field(i).Type(), depth-1) {
				return true
			}
		}
		return false
	case *types.Array:
		return mayHoldN(u.Elem(), depth-1)
	}
	return true
}

// mayShare tells whether a value of type ty can share memory with another
// value: a slice, a map, a pointer, an interface, or a struct or an array
// that holds one of them.
func mayShare(ty types.Type) bool {
	return mayShareN(ty, 8)
}

func mayShareN(ty types.Type, depth int) bool {
	if ty == nil || isHeapPtr(ty) {
		// An address of the heap (issue #90) is a plain value.
		return false
	}
	if depth == 0 {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic, *types.Signature, *types.Chan:
		return false
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if mayShareN(u.Field(i).Type(), depth-1) {
				return true
			}
		}
		return false
	case *types.Array:
		return mayShareN(u.Elem(), depth-1)
	}
	return true
}

// checkOverlap rejects a call where two arguments can be the same memory
// and the callee writes one of them (design 3.3). The receiver of a method
// counts as an argument.
func (f *funcCtx) checkOverlap(call *ast.CallExpr) {
	t := f.t
	written := map[ast.Expr]bool{}
	for _, a := range t.inoutArgs(call) {
		written[ast.Unparen(a)] = true
	}
	var args []ast.Expr
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			args = append(args, sel.X)
		}
	}
	for _, a := range call.Args {
		args = append(args, t.inoutArg(a))
	}
	_, isBig := t.bigMethodOf(call)
	for j, b := range args {
		for _, a := range args[:j] {
			wa, wb := written[ast.Unparen(a)], written[ast.Unparen(b)]
			if isBig && !(wa && wb) {
				// The model of a big.Int method takes snapshots of the
				// operands before it writes: z.Mul(z, y) is as in Go (see
				// bigint.go). Only two written arguments must not overlap.
				continue
			}
			if !wa && !wb || !mayShare(t.typeOf(a)) || !mayShare(t.typeOf(b)) || !f.overlap(a, b) {
				continue
			}
			ia, okA := ast.Unparen(a).(*ast.Ident)
			ib, okB := ast.Unparen(b).(*ast.Ident)
			if okA && okB && t.info.Uses[ia] == t.info.Uses[ib] {
				t.unsupportedShared(b, "the same slice or pointer two times in one call", RuleUnclassified)
				continue
			}
			t.unsupportedShared(b, "two arguments of a call can share memory, and the function writes one of them", RuleUnclassified)
		}
	}
}
