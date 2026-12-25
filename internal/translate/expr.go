package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"
)

// val is a translated expression. A Go comparison becomes a decidable Lean
// Prop, because the proof tactics work better on Props than on Bools.
type val struct {
	s    string
	prop bool
}

// value translates an expression to a Lean value. A Prop becomes a Bool.
func (f *funcCtx) value(e ast.Expr) string {
	v := f.expr(e)
	if v.prop {
		return "decide " + atom(v.s)
	}
	return v.s
}

// valueAs translates an expression to a value of type to: a struct value or
// nil becomes a case of an interface.
func (f *funcCtx) valueAs(e ast.Expr, to types.Type) string {
	if types.IsInterface(to) && !isNil(f.t.info, e) && isHeapPtr(f.t.info.Types[e].Type) {
		return f.t.heapNeeds(e, "a pointer to a //lean:heap type as an interface value (the sum type of an interface has values of the value model)")
	}
	if _, isTP := types.Unalias(to).(*types.TypeParam); !isTP && types.IsInterface(to) && reflectNamed(to) != "Type" && !isNil(f.t.info, e) && holdsReflect(f.t.info.Types[e].Type, map[types.Type]bool{}) {
		return f.t.unsupported(e, "a value of type "+types.TypeString(f.t.info.Types[e].Type, f.t.qualifier)+" as the interface "+types.TypeString(to, f.t.qualifier)+" (the sum type of an interface has no case for a reflect.Type or a reflect.Value)")
	}
	if isAny(to) {
		return f.toAny(e)
	}
	if k := sinkType(to); k != "" {
		return f.asSink(e, k)
	}
	if isNil(f.t.info, e) {
		return f.nilOf(to, e)
	}
	from := f.t.info.Types[e].Type
	if isError(to) && !isNil(f.t.info, e) && !isError(from) {
		return f.toError(e, from)
	}
	return f.t.convertInterface(e, f.value(e), from, to)
}

func (f *funcCtx) ident(id *ast.Ident) string {
	obj := f.t.info.Uses[id]
	if obj == nil {
		obj = f.t.info.Defs[id]
	}
	if n, ok := f.names[obj]; ok {
		return n
	}
	if fld, ok := f.stateField(obj); ok {
		return f.pkgStateRead(id, fld) // issue #134
	}
	if _, ok := f.t.pkgVarNames[obj]; ok {
		return f.t.qualified(obj.Name())
	}
	if v, ok := obj.(*types.Var); ok && v.Parent() == f.t.pkg.Scope() {
		return "sorry" // pkgVars gave the error at the declaration
	}
	if fn, ok := obj.(*types.Func); ok {
		return "(some " + f.funcRef(id, fn) + ")"
	}
	return f.t.unsupported(id, "the name "+id.Name)
}

// nilOf translates nil of type ty. A nil slice is the empty slice in the model
// (slicenil.go has the comparisons of a slice with nil),
// and a nil function is none, and a call of it panics. The comparisons with
// nil are in binary.
func (f *funcCtx) nilOf(ty types.Type, e ast.Expr) string {
	t := f.t
	if ty == nil {
		return t.unsupported(e, "nil of this type")
	}
	switch types.Unalias(ty).Underlying().(type) {
	case *types.Pointer:
		return "(none : " + t.leanType(ty, e) + ")"
	case *types.Map, *types.Slice:
		return "(default : " + t.leanType(ty, e) + ")"
	case *types.Signature:
		return "(none : " + t.leanType(ty, e) + ")"
	case *types.Interface:
		if isError(ty) {
			return "(none : Option Go2Lean.Err)"
		}
		if isAny(ty) {
			t.usesAny = true
			return "GoAny.nil"
		}
		if it := t.ifaceOf(ty); it != nil {
			return leanName(it.Name()) + ".nil"
		}
	}
	return t.unsupported(e, "nil of the type "+types.TypeString(ty, t.qualifier))
}

func (f *funcCtx) expr(e ast.Expr) val {
	t := f.t
	tv := t.info.Types[e]
	if tv.Value != nil {
		return val{s: f.constant(tv, e)}
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		v := f.expr(e.X)
		return val{s: atom(v.s), prop: v.prop}
	case *ast.Ident:
		if _, ok := t.info.Uses[e].(*types.Nil); ok {
			return val{s: f.nilOf(tv.Type, e)}
		}
		return val{s: f.ident(e)}
	case *ast.BinaryExpr:
		return f.binary(e)
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(e.X).(*ast.CompositeLit); ok && e.Op == token.AND {
			if ty := t.info.Types[lit].Type; heapNamed(ty) != nil {
				// &T{…} of a marked type: a new node (issue #90).
				return val{s: f.heapNew(lit, ty, e)}
			}
		}
		x := f.expr(e.X)
		switch e.Op {
		case token.SUB:
			return val{s: "(-" + atom(x.s) + ")"}
		case token.ADD:
			return x
		case token.XOR:
			return val{s: "(~~~" + atom(x.s) + ")"}
		case token.NOT:
			if x.prop {
				return val{s: "(¬ " + atom(x.s) + ")", prop: true}
			}
			return val{s: "(!" + atom(x.s) + ")"}
		case token.AND:
			// &T{…} allocates: the new pointer has one owner.
			if lit, ok := ast.Unparen(e.X).(*ast.CompositeLit); ok {
				return val{s: "(some " + f.compositeLit(lit) + ")"}
			}
			// &x as an argument that the call writes (issue #85): the
			// value goes back to x after the call.
			if f.isBorrowArg(e) {
				return val{s: "(some " + atom(f.value(e.X)) + ")"}
			}
			if f.isInoutArg(e) {
				return val{s: "sorry"} // checkBorrows gives the error
			}
			// &x lent to a call that only reads it (issue #88): the
			// callee gets the value.
			if ok, _ := f.lentArg(e); ok {
				return val{s: "(some " + atom(f.value(e.X)) + ")"}
			}
			// return &x: a move of x (issue #88).
			if f.returnedAddr(e) {
				return val{s: "(some " + atom(f.value(e.X)) + ")"}
			}
			return val{s: t.unsupportedShared(e, "the address of a variable (two names for one value)", f.ruleOfAddr(e))}
		case token.ARROW:
			return val{s: t.unsupported(e, "channels")}
		}
	case *ast.CallExpr:
		return f.call(e)
	case *ast.SelectorExpr:
		if t.flagSetUsage(e) {
			return val{s: t.unsupported(e, "the Usage callback of flag.FlagSet")}
		}
		if sel, ok := t.info.Selections[e]; ok && sel.Kind() == types.FieldVal {
			x := f.value(e.X)
			if t.isHeapPtrExpr(e.X) {
				// p.f of a marked type reads the node in the heap (issue #90).
				x = f.heapLoad(x)
			} else if _, isPtr := t.info.Types[e.X].Type.Underlying().(*types.Pointer); isPtr {
				// p.f with a pointer p reads (*p).f.
				x = f.deref(x)
			}
			return val{s: atom(x) + "." + modelField(sel.Recv(), e.Sel.Name)}
		}
		if l, ok := t.sysVar(e); ok {
			return val{s: l}
		}
		if l, _, ok := t.sentinel(e); ok {
			return val{s: l}
		}
		if sel, ok := t.info.Selections[e]; ok && sel.Kind() == types.MethodVal {
			return val{s: "(some " + f.methodValue(e, sel) + ")"}
		}
		if obj := t.info.Uses[e.Sel]; obj != nil && t.info.Selections[e] == nil {
			if s, ok := t.unsupportedPkgObj(e, obj); ok {
				return val{s: s}
			}
			// A variable of another package of the program: the constant
			// of its model (issue #146).
			if v, ok := obj.(*types.Var); ok && t.isDep(v.Pkg()) {
				if l, _, _, ok := t.depVar(e, v); ok {
					return val{s: l}
				}
				return val{s: "sorry"} // depVar gave the error
			}
		}
		return val{s: t.unsupported(e, "this selector")}
	case *ast.CompositeLit:
		return val{s: f.compositeLit(e)}
	case *ast.FuncLit:
		return val{s: "(some " + f.funcLit(e, nil).s + ")"}
	case *ast.IndexExpr:
		// a[i] in the less function of sort.Slice is an element.
		if sub := f.elemSub; sub != nil {
			if x, ok := ast.Unparen(e.X).(*ast.Ident); ok && t.info.Uses[x] == sub.slice {
				if i, ok := ast.Unparen(e.Index).(*ast.Ident); ok {
					for k := range sub.idx {
						if t.info.Uses[i] == sub.idx[k] {
							return val{s: sub.names[k]}
						}
					}
				}
			}
		}
		if se := t.partOf(e.X); se != nil {
			// a[lo:hi][k]: the element lo + k of a (issue #86).
			x := atom(f.value(se.X))
			if f.pure {
				lo, _ := f.partBounds(se, x)
				return val{s: fmt.Sprintf("(%s.at! (%s.toInt + %s.toInt).toNat)", x, lo, atom(f.index(e.Index)))}
			}
			return f.withSliceBase(x, func(base string) string {
				return fmt.Sprintf("%s.get (← %s)", base, f.partIdx(se, base, e.Index))
			})
		}
		xt := t.typeOf(e.X).Underlying()
		switch xt.(type) {
		case *types.Slice, *types.Array:
		case *types.Map:
			// m[k] is the value of k, or the zero value: it does not panic.
			return val{s: t.mapFind(atom(f.value(e.X)), atom(f.value(e.Index)), xt.(*types.Map), e)}
		default:
			if !isString(xt) {
				return val{s: t.unsupported(e, "index of "+types.TypeString(xt, t.qualifier))}
			}
		}
		a := atom(f.value(e.X))
		i := atom(f.index(e.Index))
		if f.pure {
			// For an invariant: the loop ends only after the index was in range.
			return val{s: fmt.Sprintf("(%s.at! %s.toInt.toNat)", a, i)}
		}
		return val{s: fmt.Sprintf("(← %s.get %s)", a, i)}
	case *ast.SliceExpr:
		// A copy (lean/Go2Lean/Sub.lean). checkAliasing permits a slice
		// expression on a slice only where no write can be seen through it.
		if f.pure {
			return val{s: t.unsupported(e, "a slice expression in a loop condition")}
		}
		if f.fd != nil {
			if call := f.callOfArg(e); call != nil {
				if b, ok := f.ownedPointerArrayCopy(call, e); ok {
					x := f.value(e.X)
					if b.indirect {
						x = f.deref(x)
					}
					return val{s: x}
				}
			}
		}
		if _, ptr := t.typeOf(e.X).Underlying().(*types.Pointer); ptr {
			// len(p[:]) still evaluates the implicit dereference and can
			// panic. The view cannot outlive this immediate observation.
			if f.fd != nil && e.Low == nil && e.High == nil && !e.Slice3 {
				if c, ok := f.parentOf(e).(*ast.CallExpr); ok && isBuiltinCall(t.info, c, "len") {
					return val{s: f.deref(f.value(e.X))}
				}
			}
			return val{s: t.unsupported(e, "a slice of an array pointer outside len(p[:]) or an owned copy destination (#391)")}
		}
		base := atom(f.value(e.X))
		slice := func(x string) string {
			lo, hi := f.partBounds(e, x)
			if e.Slice3 {
				return fmt.Sprintf("%s.slice3 %s %s %s", x, lo, hi, atom(f.intIndex(e.Max)))
			}
			if f.isBorrowArg(e) {
				// Slice.splice puts a writable borrow back after the call.
				return fmt.Sprintf("%s.extract %s %s", x, lo, hi)
			}
			return fmt.Sprintf("%s.slice %s %s", x, lo, hi)
		}
		if e.High == nil {
			return f.withSliceBase(base, slice)
		}
		return val{s: "(← " + slice(base) + ")"}

	case *ast.StarExpr:
		if t.isHeapPtrExpr(e.X) {
			// *p of a marked type: a copy of the node, which must have no
			// memory to share (issue #90).
			if n := heapPtrElem(t.typeOf(e.X)); mayShare(n.Underlying()) {
				return val{s: t.heapNeeds(e, "*p of the //lean:heap type "+n.Obj().Name()+", which has a slice, a map or a pointer (a copy of the node would share memory)")}
			}
			return val{s: f.heapLoad(f.value(e.X))}
		}
		return val{s: f.deref(f.value(e.X))}
	case *ast.TypeAssertExpr:
		if t.dynSubject(t.info.Types[e.X].Type) {
			return val{s: f.assertExpr(e)}
		}
		it := t.ifaceOf(t.info.Types[e.X].Type)
		named, ok := t.info.Types[e.Type].Type.(*types.Named)
		if it == nil || !ok {
			return val{s: t.unsupported(e, "this type assertion")}
		}
		return val{s: fmt.Sprintf("(← match %s with | .%s v => pure v | _ => throw (.panic \"interface conversion\"))",
			atom(f.value(e.X)), leanName(named.Obj().Name()))}
	}
	return val{s: t.unsupported(e, fmt.Sprintf("expression %T", e))}
}

// stringLit gives a Go string constant as a Lean GoString: its bytes.
func stringLit(v string) string {
	if v == "" {
		return "(default : GoString)"
	}
	bs := make([]string, len(v))
	for i := 0; i < len(v); i++ {
		bs[i] = strconv.Itoa(int(v[i]))
	}
	return "(GoString.ofList [" + strings.Join(bs, ", ") + "])"
}

// intIndex translates an index or a bound as an Int64.
func (f *funcCtx) intIndex(e ast.Expr) string {
	i := f.value(e)
	if f.t.info.Types[e].Value == nil && f.t.leanType(f.t.info.Types[e].Type, e) != "Int64" {
		i = "(conv " + atom(i) + " : Int64)"
	}
	return i
}

// constant gives a Go constant as a Lean literal.
func (f *funcCtx) constant(tv types.TypeAndValue, at ast.Expr) string {
	switch tv.Value.Kind() {
	case constant.Bool:
		return strconv.FormatBool(constant.BoolVal(tv.Value))
	case constant.Int:
		if tv.Type != nil && isFloat(tv.Type) {
			return f.floatConstant(tv, at)
		}
		s := tv.Value.ExactString()
		if strings.HasPrefix(s, "-") {
			return "(" + s + ")"
		}
		return s
	case constant.String:
		return stringLit(constant.StringVal(tv.Value))
	case constant.Float:
		return f.floatConstant(tv, at)
	}
	return f.t.unsupported(at, "this constant")
}

// floatConstant gives a Go constant of a float type as the Lean float with
// the same bits (the constant, rounded to the type, as Go does).
func (f *funcCtx) floatConstant(tv types.TypeAndValue, at ast.Expr) string {
	if tv.Type != nil && types.Identical(tv.Type.Underlying(), types.Typ[types.Float32]) {
		v, _ := constant.Float32Val(tv.Value)
		return fmt.Sprintf("(Float32.ofBits 0x%08x)", math.Float32bits(v))
	}
	v, _ := constant.Float64Val(tv.Value)
	return fmt.Sprintf("(Float.ofBits 0x%016x)", math.Float64bits(v))
}

func (f *funcCtx) binary(e *ast.BinaryExpr) val {
	t := f.t
	xt := t.info.Types[e.X].Type
	switch e.Op {
	case token.LAND, token.LOR:
		x := f.expr(e.X)
		y := f.expr(e.Y)
		if strings.Contains(y.s, "(←") {
			// Go does not evaluate the right side if the left side decides
			// the result. Lean lifts (← …) to before the expression, so the
			// right side must be in its own branch.
			ys := y.s
			if y.prop {
				ys = "decide " + atom(ys)
			}
			xs := x.s
			if e.Op == token.LAND {
				return val{s: fmt.Sprintf("(← if %s then (do return %s) else pure false)", xs, ys)}
			}
			return val{s: fmt.Sprintf("(← if %s then pure true else (do return %s))", xs, ys)}
		}
		if x.prop && y.prop {
			op := " ∧ "
			if e.Op == token.LOR {
				op = " ∨ "
			}
			return val{s: "(" + atom(x.s) + op + atom(y.s) + ")", prop: true}
		}
		op := " && "
		if e.Op == token.LOR {
			op = " || "
		}
		return val{s: "(" + atom(f.boolOf(x)) + op + atom(f.boolOf(y)) + ")"}
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		if v, ok := f.reflectCompare(e); ok {
			return v
		}
		nilable := func(ty types.Type) bool { return t.ifaceOf(ty) != nil || isAny(ty) }
		if nilable(xt) || (isNil(t.info, e.X) && nilable(t.info.Types[e.Y].Type)) {
			other := e.X
			if isNil(t.info, e.X) {
				other = e.Y
			} else if !isNil(t.info, e.Y) {
				return val{s: t.unsupported(e, "comparison of two interface values")}
			}
			if e.Op == token.EQL {
				return val{s: atom(f.value(other)) + ".isNil"}
			}
			return val{s: "(!" + atom(f.value(other)) + ".isNil)"}
		}
		if isMap(xt) || (isNil(t.info, e.X) && isMap(t.info.Types[e.Y].Type)) {
			other := e.X
			if isNil(t.info, e.X) {
				other = e.Y
			}
			if e.Op == token.EQL {
				return val{s: "(" + atom(f.value(other)) + ".live = false)", prop: true}
			}
			return val{s: "(" + atom(f.value(other)) + ".live = true)", prop: true}
		}
		if isError(xt) && !isNil(t.info, e.X) && !isNil(t.info, e.Y) && (e.Op == token.EQL || e.Op == token.NEQ) {
			// err == ErrX: err is the sentinel ErrX.
			for _, pair := range [][2]ast.Expr{{e.X, e.Y}, {e.Y, e.X}} {
				if _, id, ok := t.sentinel(pair[1]); ok {
					s := "(Err.isSentinel " + atom(f.value(pair[0])) + " " + strconv.Quote(id) + ")"
					if e.Op == token.NEQ {
						s = "(!" + s + ")"
					}
					return val{s: s}
				}
			}
			return val{s: t.unsupportedIn(e, "comparison of two error values, other than with nil or a package-level variable with an errors.New value (each errors.New makes a new error)", issueErrors)}
		}
		if isNil(t.info, e.X) || isNil(t.info, e.Y) {
			other := t.info.Types[e.X].Type
			if isNil(t.info, e.X) {
				other = t.info.Types[e.Y].Type
			}
			switch other.Underlying().(type) {
			case *types.Slice:
				if isNetBytes(other) && (e.Op == token.EQL || e.Op == token.NEQ) {
					// An empty net.IP is nil where the program cannot make another (netip.go).
					x := e.X
					if isNil(t.info, e.X) {
						x = e.Y
					}
					if f.netNilOK(x) {
						op := " == 0)"
						if e.Op == token.NEQ {
							op = " != 0)"
						}
						return val{s: "(" + atom(f.value(x)) + ".size" + op}
					}
					return val{s: t.unsupportedFix(e, "comparison of a net.IP or net.IPMask with nil other than of the result of net.ParseIP or To4, or of a local variable that has only such values", "comparison of a net.IP with nil of a value that can be an empty IP that is not nil (net.IP{} and a nil IP differ in Go, and the model has one empty value)", "Compare the result of net.ParseIP or To4 with nil, or test len(ip) == 0 (issue #608)")}
				}
				x := e.X
				if isNil(t.info, e.X) {
					x = e.Y
				}
				if e.Op == token.EQL || e.Op == token.NEQ {
					if s, ok := t.sliceNil(x, atom(f.value(x)), e.Op == token.NEQ); ok {
						return val{s: s}
					}
				}
				return val{s: t.unsupportedIn(e, sliceNilReason, issueLanguage)}
			}
		}
		if why := t.sysCompare(e); why != "" {
			return val{s: t.unsupported(e, why)}
		}
		if isHeapPtr(xt) && !isNil(t.info, e.X) && !isNil(t.info, e.Y) {
			// Two addresses of the heap (issue #90).
			op := " = "
			if e.Op == token.NEQ {
				op = " ≠ "
			}
			return val{s: "(" + atom(f.value(e.X)) + op + atom(f.value(e.Y)) + ")", prop: true}
		}
		_, isFuncX := xt.Underlying().(*types.Signature)
		if _, isPtr := xt.Underlying().(*types.Pointer); isPtr || isNil(t.info, e.X) || isError(xt) || isFuncX {
			// Only a comparison with nil: the model has no pointer identity.
			other := e.X
			if isNil(t.info, e.X) {
				other = e.Y
			} else if !isNil(t.info, e.Y) {
				return val{s: t.unsupportedShared(e, "comparison of two pointers (the model has no pointer identity)", RuleHeap)}
			}
			fn := ".isNone"
			if e.Op == token.NEQ {
				fn = ".isSome"
			}
			return val{s: atom(f.value(other)) + fn}
		}
		if containsTime(xt, map[types.Type]bool{}) {
			return val{s: t.unsupported(e, "comparison of "+types.TypeString(xt, t.qualifier)+" with a time.Time in it (Go compares the location and the monotonic clock too: use Equal)")}
		}
		if containsFloat(xt, map[types.Type]bool{}) && !isFloat(xt) {
			return val{s: t.unsupported(e, "comparison of "+types.TypeString(xt, t.qualifier)+" (it has a float, and the model has no equality of floats that Go would use for a struct)")}
		}
		if isFloat(xt) {
			// IEEE 754: NaN is not equal to itself. Lean's == on a float is the
			// same (Float.beq); < and ≤ are decidable but opaque.
			x, y := atom(f.value(e.X)), atom(f.value(e.Y))
			switch e.Op {
			case token.EQL:
				return val{s: "(" + x + " == " + y + ")"}
			case token.NEQ:
				return val{s: "(!(" + x + " == " + y + "))"}
			}
			op := map[token.Token]string{token.LSS: " < ", token.LEQ: " ≤ ", token.GTR: " > ", token.GEQ: " ≥ "}[e.Op]
			return val{s: "(" + x + op + y + ")", prop: true}
		}
		_, isTP := xt.(*types.TypeParam)
		if !isInteger(xt) && !isBool(xt) && !isString(xt) && !(isTP && (e.Op == token.EQL || e.Op == token.NEQ || isOrdered(xt))) {
			if _, ok := xt.Underlying().(*types.Struct); !ok || (e.Op != token.EQL && e.Op != token.NEQ) {
				return val{s: t.unsupported(e, "comparison of "+types.TypeString(xt, t.qualifier))}
			}
			if t.keyNeedsPointerIdentity(xt) {
				return val{s: t.unsupportedShared(e, "comparison of "+types.TypeString(xt, t.qualifier)+", which has a pointer that is not to a //lean:heap type (the value model compares the pointed-to values, not the addresses)", RuleHeap)}
			}
			if containsError(xt, map[types.Type]bool{}) {
				return val{s: t.unsupportedIn(e, "comparison of structs with an error field (each errors.New makes a new error)", issueErrors)}
			}
		}
		op := map[token.Token]string{
			token.EQL: " = ", token.NEQ: " ≠ ", token.LSS: " < ",
			token.LEQ: " ≤ ", token.GTR: " > ", token.GEQ: " ≥ ",
		}[e.Op]
		if t.opts.Defect == "lt-as-le" && e.Op == token.LSS {
			op = " ≤ "
		}
		x, y := atom(f.value(e.X)), ""
		if isEmptyStruct(xt) || isEmptyStruct(t.typeOf(e.Y)) {
			y = f.valueAs(e.Y, xt) // struct{} and a named type
		} else {
			y = f.value(e.Y)
		}
		return val{s: "(" + x + op + atom(y) + ")", prop: true}
	}
	return val{s: f.binop(e.Op, e.X, e.Y, t.info.Types[e].Type, e)}
}

// deref reads the value that a pointer points to. It panics if the pointer
// is nil. In a loop invariant, it is the value or the zero value.
func (f *funcCtx) deref(p string) string {
	if f.pure {
		return "(" + atom(p) + ".getD default)"
	}
	return "(← Ptr.get " + atom(p) + ")"
}

func isNil(info *types.Info, e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	_, ok = info.Uses[id].(*types.Nil)
	return ok
}

func (f *funcCtx) boolOf(v val) string {
	if v.prop {
		return "decide " + atom(v.s)
	}
	return v.s
}

// binop translates an integer operation x op y of type ty.
func (f *funcCtx) binop(op token.Token, x, y ast.Expr, ty types.Type, at ast.Node) string {
	t := f.t
	if isString(ty) && op == token.ADD {
		if f.pure {
			// The same bytes as concat, which does not panic here: the
			// loop body evaluated the condition before.
			return "(GoString.append " + atom(f.value(x)) + " " + atom(f.value(y)) + ")"
		}
		return "(← GoString.concat " + atom(f.value(x)) + " " + atom(f.value(y)) + ")"
	}
	if isFloat(ty) {
		switch op {
		case token.ADD, token.SUB, token.MUL, token.QUO:
			// A float operation never panics: x / 0 is an infinity or NaN.
			return "(" + atom(f.value(x)) + " " + op.String() + " " + atom(f.value(y)) + ")"
		}
		return t.unsupported(at, "operator "+op.String()+" on "+types.TypeString(ty, t.qualifier))
	}
	if !isInteger(ty) {
		return t.unsupported(at, "operator "+op.String()+" on "+types.TypeString(ty, t.qualifier))
	}
	xs := atom(f.value(x))
	var ys string
	if lit, ok := y.(*ast.BasicLit); ok && lit.Kind == token.INT {
		ys = lit.Value
	} else {
		ys = atom(f.value(y))
	}
	// A constant gets the type that Go infers for it (the type of the
	// operation), also in a position where Lean would not: in 9 * (c >>> 6)
	// with c a byte, Lean elaborates 9 as a Nat (issue #331). The count of
	// a shift keeps its own type.
	{
		lt := t.leanType(ty, at)
		if t.info.Types[x].Value != nil {
			xs = "(" + strip(xs) + " : " + lt + ")"
		}
		if t.info.Types[y].Value != nil && op != token.SHL && op != token.SHR {
			ys = "(" + strip(ys) + " : " + lt + ")"
		}
	}
	switch op {
	case token.ADD, token.SUB, token.MUL:
		return "(" + xs + " " + op.String() + " " + ys + ")"
	case token.QUO, token.REM:
		sym := "/"
		fn := "goDiv"
		if op == token.REM {
			sym, fn = "%", "goMod"
		}
		if c := t.info.Types[y].Value; f.pure || (c != nil && constant.Sign(c) != 0) {
			return "(" + xs + " " + sym + " " + ys + ")"
		}
		// Go panics on division by zero; Lean gives 0.
		return "(← " + fn + " " + xs + " " + ys + ")"
	}
	switch op {
	case token.AND:
		return "(" + xs + " &&& " + ys + ")"
	case token.OR:
		return "(" + xs + " ||| " + ys + ")"
	case token.XOR:
		return "(" + xs + " ^^^ " + ys + ")"
	case token.AND_NOT:
		return "(" + xs + " &&& ~~~" + ys + ")"
	case token.SHL, token.SHR:
		c := t.info.Types[y].Value
		if c == nil {
			return f.varShift(op, xs, y, ty, at)
		}
		n, ok := constant.Int64Val(constant.ToInt(c))
		if !ok || n < 0 || n >= int64(intBits(ty)) {
			return t.unsupported(at, "shift count that is not less than the width of the type")
		}
		sym := " <<< "
		if op == token.SHR {
			sym = " >>> "
		}
		return "(" + xs + sym + strconv.FormatInt(n, 10) + ")"
	}
	return t.unsupported(at, "operator "+op.String())
}

// varShift translates x << y and x >> y for a count y that is not a
// constant. Go gives 0 (or -1 for >> of a negative x) when y is not less
// than the width; Lean takes y modulo the width, so the model tests y.
func (f *funcCtx) varShift(op token.Token, xs string, y ast.Expr, ty types.Type, at ast.Node) string {
	t := f.t
	yt := t.typeOf(y)
	if !isInteger(yt) || isSigned(yt) {
		// Go panics on a negative count.
		return t.unsupported(at, "shift by a signed value that is not a constant")
	}
	w := intBits(ty)
	lt := t.leanType(ty, at)
	if _, isTP := t.substType(ty).(*types.TypeParam); !isTP {
		// A named type is an abbreviation of its underlying type, which has the ofNat.
		lt = t.leanType(t.substType(ty).Underlying(), at)
	}
	n := atom(f.value(y)) + ".toNat"
	shifted := fmt.Sprintf("(%s %s %s.ofNat %s)", xs, map[token.Token]string{token.SHL: "<<<", token.SHR: ">>>"}[op], lt, n)
	over := "0"
	if op == token.SHR && isSigned(ty) {
		over = fmt.Sprintf("(if %s < 0 then -1 else 0)", xs)
	}
	return fmt.Sprintf("(if %s < %d then %s else %s)", n, w, shifted, over)
}

func (f *funcCtx) call(c *ast.CallExpr) val {
	t := f.t
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		return val{s: f.conversion(c, tv.Type)}
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch b.Name() {
			case "min", "max":
				if len(c.Args) == 0 || !isInteger(t.info.Types[c].Type) {
					return val{s: t.unsupported(c, b.Name()+" on this type")}
				}
				s := f.value(c.Args[0])
				for _, a := range c.Args[1:] {
					s = fmt.Sprintf("(%s %s %s)", b.Name(), atom(s), atom(f.value(a)))
				}
				return val{s: s}
			case "panic":
				return val{s: "(← throw " + f.panicValue(c) + ")"}
			case "len":
				at := t.typeOf(c.Args[0])
				if se := t.partOf(c.Args[0]); se != nil && f.pure {
					// len(a[lo:hi]) in a loop condition: the bounds are in
					// range, else the loop panics before.
					lo, hi := f.partBounds(se, atom(f.value(se.X)))
					return val{s: fmt.Sprintf("(%s - %s)", hi, lo)}
				}
				switch at.Underlying().(type) {
				case *types.Slice, *types.Array, *types.Map:
					return val{s: atom(f.value(c.Args[0])) + ".len"}
				}
				if isString(at) {
					return val{s: atom(f.value(c.Args[0])) + ".len"}
				}
				return val{s: t.unsupported(c, "len of this type")}
			case "new":
				et := t.info.Types[c.Args[0]].Type
				if heapNamed(et) != nil {
					return val{s: f.heapNew(nil, et, c)}
				}
				return val{s: "(some (" + t.zero(et, c) + " : " + t.leanType(et, c) + "))"}
			case "make":
				mt := t.info.Types[c.Args[0]].Type
				if isMap(mt) {
					// A size hint has no effect on the map. Go evaluates
					// it and ignores its value, also a negative one (no
					// panic), so the model evaluates it for its effects.
					if len(c.Args) == 2 && t.info.Types[c.Args[1]].Value == nil {
						return val{s: fmt.Sprintf("((fun _ => (GoMap.make : %s)) %s)", t.leanType(mt, c), atom(f.value(c.Args[1])))}
					}
					return val{s: "(GoMap.make : " + t.leanType(mt, c) + ")"}
				}
				st, ok := mt.Underlying().(*types.Slice)
				if !ok {
					return val{s: t.unsupported(c, "make of this type")}
				}
				// The elements are `default` of the element type. If that is
				// not the Go zero value (a fixed array has elements), the
				// call gets an Inhabited instance of the zero value
				// (issue #388).
				et := t.leanType(st.Elem(), c)
				mk := func(name string) string {
					if t.defaultIsZero(st.Elem()) {
						return "Slice." + name
					}
					return fmt.Sprintf("@Slice.%s %s ⟨%s⟩", name, atom(et), t.zero(st.Elem(), c))
				}
				if len(c.Args) == 3 {
					// The model has no capacity: Slice.makeCap checks it and
					// ignores it.
					return val{s: fmt.Sprintf("(← (%s %s %s : GoM (Slice %s)))", mk("makeCap"), atom(f.intIndex(c.Args[1])), atom(f.intIndex(c.Args[2])), et)}
				}
				return val{s: fmt.Sprintf("(← (%s %s : GoM (Slice %s)))", mk("make"), atom(f.intIndex(c.Args[1])), et)}
			case "append":
				// append(p, …) on the parameter of an append function, in a
				// return (checkAppendRet): a new slice in the model.
				if own := f.appendParam(); own != nil && len(c.Args) > 0 {
					if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok && t.info.Uses[id] == own {
						cur := f.ident(id)
						if c.Ellipsis.IsValid() {
							// return append(p, b...) (issue #94).
							return val{s: fmt.Sprintf("(← %s.pushAll %s)", cur, atom(f.spreadValue(c.Args[1])))}
						}
						for _, x := range c.Args[1:] {
							cur = fmt.Sprintf("(← %s.push %s)", atom(cur), atom(f.value(x)))
						}
						return val{s: cur}
					}
				}
				// A move (issue #87): b := append(a, v), with a not used
				// after it. sharedCopies follows b as a copy of a.
				if rule := f.ruleOfAppend(c); rule != RuleMove || c.Ellipsis.IsValid() || len(c.Args) < 2 || !f.appendDecl(c) {
					return val{s: t.unsupportedShared(c, "append other than a = append(a, …)", rule)}
				}
				cur := f.value(c.Args[0])
				for _, x := range c.Args[1:] {
					cur = fmt.Sprintf("(← %s.push %s)", atom(cur), atom(f.value(x)))
				}
				return val{s: cur}
			case "delete":
				return val{s: t.unsupported(c, "delete other than as a statement on a map variable")}
			}
			return val{s: t.unsupported(c, "builtin "+b.Name())}
		}
	}
	if isErrorsNew(t.info, c) {
		return val{s: "(errorsNew " + atom(f.value(c.Args[0])) + ")"}
	}
	if s, ok := f.errorsCall(c); ok {
		return val{s: s}
	}
	if s, ok := f.scannerCall(c); ok {
		return val{s: s}
	}
	if s, ok := f.fmtCall(c); ok {
		return val{s: s}
	}
	if s, ok := f.stateRead(c); ok {
		return val{s: s}
	}
	if s, ok := f.syncMapLoad(c); ok {
		return val{s: "(← " + s + ")"}
	}
	if t.stateWrite(c) != nil {
		return val{s: t.unsupported(c, "a call that writes a buffer or a builder, in an expression (use it as a statement, or assign its results)")}
	}
	if s, kind, ok := f.sysCall(c); ok {
		if kind == sysStmt {
			return val{s: t.unsupported(c, "the results of "+f.t.callName(c)+" (the model writes and gives no count or error): use it as a statement")}
		}
		return val{s: "(← " + s + ")"}
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Error" && isError(t.info.Types[sel.X].Type) {
		if why := t.errorCallEffectOf(sel.X); why != "" {
			return val{s: t.unsupportedFix(c, "a call of Error() of an error, with an error type that is not in the model and whose Error is not pure or can panic",
				"a call of Error() of an error can run the Error method of "+why+". The model does not have this error type, so it does not run the method, and an effect of it (a write of a variable, a panic) is lost (issue #859)",
				"Make the Error method pure, with nothing in it that can panic, or make the type one that the model has (a struct of integers, bools, strings and errors, not generic)")}
		}
		return val{s: "(← Err.error " + atom(f.value(sel.X)) + ")"}
	}
	if len(t.inoutArgs(c)) > 0 {
		if r, ok := f.hoisted[c]; ok {
			return val{s: r}
		}
		why := f.inoutWhy[c]
		if why == "" {
			why = "the call is in a place where the model cannot make the call before the statement, as the condition of a loop or a case"
		}
		what := "a call of a function that writes an argument, in an expression"
		return val{s: t.unsupportedFix(c, what,
			"a call of "+t.callName(c)+", which writes an argument or locks a mutex of it, in an expression: "+why,
			"Give the result to a variable in a statement of its own.")}
	}
	return val{s: "(← " + f.callTerm(c) + ")"}
}

// callTerm translates a call of a function in the package to a GoM term.
func (f *funcCtx) callTerm(c *ast.CallExpr) string {
	t := f.t
	if s, ok := f.stateCall(c); ok {
		return s
	}
	if s, ok := f.syncMapLoad(c); ok {
		return s
	}
	if s, kind, ok := f.sysCall(c); ok {
		if kind == sysStmt && f.stmtCall != c {
			return t.unsupported(c, "the results of "+t.callName(c)+" (the model writes and gives no count or error): use it as a statement")
		}
		return s
	}
	if isBuiltinCall(t.info, c, "copy") && len(c.Args) == 2 {
		return f.copyTerm(c)
	}
	fn := t.calledFunc(c)
	if fn == nil {
		if it, m := t.ifaceCall(c); it != nil {
			sel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
			s := leanName(it.Name()) + "." + t.methodName(it.Type().(*types.Named), m.Name()) + " " + atom(f.value(sel.X))
			return s + f.callArgs(c, m.Type().(*types.Signature), nil)
		}
		if sig := t.funcValueSig(c); sig != nil {
			return f.funcValueCall(c, sig)
		}
		return t.unsupportedCall(c)
	}
	if unnamedRecv(fn) {
		return t.unsupported(c, "calls of methods of types that have no name")
	}
	if t.isInputFunc(fn) {
		f.needIO(c)
	}
	if t.floatTypeArg(c) {
		return t.unsupported(c, "a call of a generic function with a float type argument (NaN is not equal to itself, so the model has no equality or order of floats)")
	}
	t.checkCallTypeArgs(c)
	t.checkLibElems(c, fn)
	s := t.callableLeanName(fn)
	if it, m := t.ifaceCall(c); it != nil && m == fn {
		// A method that the interface embeds (issue #342): the dispatcher
		// is on the interface of x, not on the one that declares the method.
		s = leanName(it.Name()) + "." + t.methodName(it.Type().(*types.Named), m.Name())
	}
	if suffix := t.callInstance(c, fn); suffix != "" {
		// An instance of a function with union constraints: no type arguments.
		if t.depHeap(fn) != nil {
			return t.unsupportedIn(c, "a cross-package heap call of a generic function", issuePackageHeap)
		}
		return f.instanceCall(s+"_"+suffix, c, fn)
	}
	if m, ok := t.stdModel(fn); ok {
		if (isPkgFunc(t.info, c, "bytes", "NewBuffer") || isPkgFunc(t.info, c, "bytes", "NewReader")) && len(c.Args) == 1 && !t.freshSlice(c.Args[0]) {
			t.unsupported(c.Args[0], "the slice of "+t.callName(c)+" that another name has (the buffer or the reader uses the memory of the slice, so a later write through the slice would change what it reads: pass a new slice, such as []byte(s), make([]byte, n), nil or the result of a call)")
		}
		if t.inputCall(c) {
			f.needIO(c) // math.Float64bits of a NaN: see inputs.go
		}
		return f.stdCall(s, m, c)
	}
	// Explicit type arguments: F[int, bool](x) → (F (T := Int64) (U := Bool) x).
	var targs []ast.Expr
	switch ix := ast.Unparen(c.Fun).(type) {
	case *ast.IndexExpr:
		targs = []ast.Expr{ix.Index}
	case *ast.IndexListExpr:
		targs = ix.Indices
	}
	if len(targs) > 0 {
		tps := fn.Type().(*types.Signature).TypeParams()
		for i, ta := range targs {
			if tps != nil && i < tps.Len() {
				s += fmt.Sprintf(" (%s := %s)", leanName(tps.At(i).Obj().Name()), t.leanType(t.info.Types[ta].Type, c))
			}
		}
	}
	s = f.recCall(s, fn)
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && fn.Type().(*types.Signature).Recv() != nil && (fn.Pkg() == t.pkg || t.isDep(fn.Pkg())) {
		recv := f.value(sel.X)
		_, wantPtr := fn.Type().(*types.Signature).Recv().Type().(*types.Pointer)
		_, havePtr := t.info.Types[sel.X].Type.Underlying().(*types.Pointer)
		switch {
		case wantPtr && !havePtr && f.isBorrowArg(sel.X):
			// x.M() where M writes its receiver (issue #85): the value goes
			// back to x after the call.
			recv = "(some " + atom(recv) + ")"
		case wantPtr && !havePtr && f.isInoutArg(sel.X):
			return "sorry" // checkBorrows gives the error
		case wantPtr && !havePtr:
			// M only reads its receiver (issue #88): if it does not keep
			// it, the method gets the value.
			ok, rule := f.lentArg(sel.X)
			if !ok {
				return t.unsupportedShared(c, "a method with a pointer receiver on a value (it takes the address of the value)", rule)
			}
			recv = "(some " + atom(recv) + ")"
		case !wantPtr && havePtr:
			recv = f.deref(recv)
		}
		s += " " + atom(recv)
	}
	if len(c.Args) == 1 {
		if tup, ok := t.info.Types[c.Args[0]].Type.(*types.Tuple); ok && tup.Len() > 1 {
			return t.unsupported(c, "f(g()) with a multi-value g")
		}
	}
	term := f.liftPackage(c, fn, s+f.callArgs(c, fn.Type().(*types.Signature), nil))
	return f.dropPacked(term, c, fn)
}

// dropPacked takes the final value of the ... parameter out of the results
// of a call that writes it, if the call passes separate arguments: they
// are in a new slice, so the caller does not see the writes (see
// packedParam). The final value is the last result in the model.
func (f *funcCtx) dropPacked(term string, c *ast.CallExpr, fn *types.Func) string {
	t := f.t
	p := packedParam(c, fn)
	inout := t.inoutOf(fn)
	if p < 0 || !slices.Contains(inout, p) {
		return term
	}
	total := t.resultCount(c) + len(inout)
	r := f.tmp("r")
	var keep []string
	for k := 0; k < total-1; k++ {
		keep = append(keep, r+proj(k, total))
	}
	v := "()"
	if len(keep) > 0 {
		v = tuple(keep)
	}
	return fmt.Sprintf("(%s >>= fun %s => pure %s)", atom(term), r, atom(v))
}

// callArgs translates the arguments of a call of a function with the
// signature sig, each with a space before it. The arguments of a ...
// parameter become one slice, as in Go, unless the call passes a slice
// with s...: then that slice is the parameter. subst, if not nil, gives the
// type of a parameter in an instance of a generic function.
func (f *funcCtx) callArgs(c *ast.CallExpr, sig *types.Signature, subst func(types.Type) types.Type) string {
	t := f.t
	params := sig.Params()
	ptype := func(i int) types.Type {
		ty := params.At(i).Type()
		if subst != nil {
			ty = subst(ty)
		}
		return ty
	}
	// The signature of the instance that this call uses, if the function
	// is generic. A nil argument takes the type of its parameter in the
	// instance ([]Rec, not []T): T is not in scope in the caller (#392).
	isig, _ := t.info.Types[c.Fun].Type.(*types.Signature)
	if isig != nil && isig.Params().Len() != params.Len() {
		isig = nil
	}
	pack := sig.Variadic() && !c.Ellipsis.IsValid()
	n := len(c.Args)
	if pack {
		n = params.Len() - 1
	}
	s := ""
	for i, a := range c.Args[:n] {
		if i < params.Len() && isig != nil && isNil(t.info, a) {
			ty := isig.Params().At(i).Type()
			if subst != nil {
				ty = subst(ty)
			}
			s += " " + atom(f.valueAs(a, ty))
		} else if i < params.Len() {
			s += " " + atom(f.valueAs(a, ptype(i)))
		} else {
			s += " " + atom(f.value(a))
		}
	}
	if pack {
		// The slice type of the ... parameter in this call: with the type
		// arguments of a generic function, which go/types records for c.Fun.
		st := ptype(params.Len() - 1)
		if isig, ok := t.typeOf(c.Fun).(*types.Signature); ok && isig.Variadic() {
			st = isig.Params().At(isig.Params().Len() - 1).Type()
		}
		elem := st.(*types.Slice).Elem()
		var elems []string
		for _, a := range c.Args[n:] {
			elems = append(elems, f.valueAs(a, elem))
		}
		s += fmt.Sprintf(" (Slice.ofList [%s] : %s)", strings.Join(elems, ", "), t.leanType(st, c))
	}
	return s
}

// stdCall translates a call of a standard library function with a Lean
// model. Lean infers the type arguments from the arguments. A variadic
// model takes the arguments of the ... parameter as one slice.
func (f *funcCtx) stdCall(s string, m stdModel, c *ast.CallExpr) string {
	t := f.t
	if m.sortIface {
		return f.sortIfaceCall(s, c)
	}
	if m.seq != nil {
		return f.seqCall(s, m.seq, c)
	}
	if m.lessSlice {
		a, ok := ast.Unparen(c.Args[0]).(*ast.Ident)
		if len(c.Args) != 2 || !ok {
			return t.unsupported(c, "sort.Slice of a slice that is not a variable")
		}
		return s + " " + atom(f.value(a)) + " " + atom(f.lessLit(a, c.Args[1]))
	}
	sig, ok := t.info.Types[c.Fun].Type.(*types.Signature)
	if !ok {
		return t.unsupported(c, "this call")
	}
	params := sig.Params()
	if len(c.Args) == 1 {
		if tup, ok := t.info.Types[c.Args[0]].Type.(*types.Tuple); ok && tup.Len() > 1 {
			return t.unsupported(c, "f(g()) with a multi-value g")
		}
	}
	n := len(c.Args)
	if m.variadic {
		n = params.Len() - 1
	} else if c.Ellipsis.IsValid() {
		return t.unsupported(c, "variadic calls")
	}
	for i := 0; i < n && i < len(c.Args); i++ {
		if _, isFunc := params.At(i).Type().Underlying().(*types.Signature); isFunc {
			// The model of the library takes a Lean function.
			s += " " + atom(f.funcRaw(c.Args[i]))
			continue
		}
		s += " " + atom(f.valueAs(c.Args[i], params.At(i).Type()))
	}
	if m.variadic {
		st := params.At(params.Len() - 1).Type()
		if c.Ellipsis.IsValid() {
			s += " " + atom(f.value(c.Args[n]))
		} else {
			elem := st.(*types.Slice).Elem()
			var elems []string
			for _, a := range c.Args[n:] {
				elems = append(elems, f.valueAs(a, elem))
			}
			s += fmt.Sprintf(" (Slice.ofList [%s] : %s)", strings.Join(elems, ", "), t.leanType(st, c))
		}
	}
	return s
}

// panicValue gives the GoError of a call of panic. Its message is the text of
// a constant string, except one that starts as StopPrefix, which run-diff
// reads as a recursion that the model does not know.
func (f *funcCtx) panicValue(c *ast.CallExpr) string {
	msg := "panic"
	if len(c.Args) == 1 {
		if v := f.t.info.Types[c.Args[0]].Value; v != nil && v.Kind() == constant.String {
			if s := constant.StringVal(v); !strings.HasPrefix(s, StopPrefix) {
				msg = s
			}
		}
	}
	return "(.panic " + strconv.Quote(msg) + ")"
}

// isByteSlice tells if a type is []byte (or a named type of it).
func isByteSlice(ty types.Type) bool {
	sl, ok := ty.Underlying().(*types.Slice)
	return ok && types.Identical(sl.Elem(), types.Typ[types.Byte])
}

// conversion translates T(x) for integer types. Go converts by truncation
// or sign extension, that is, modulo 2^n.
func (f *funcCtx) conversion(c *ast.CallExpr, to types.Type) string {
	t := f.t
	if len(c.Args) != 1 {
		return t.unsupported(c, "this conversion")
	}
	from := t.info.Types[c.Args[0]].Type
	if isAny(to) {
		return f.toAny(c.Args[0])
	}
	if isNil(t.info, c.Args[0]) && isSliceType(to) {
		return f.nilOf(to, c) // []int(nil)
	}
	if types.Identical(from.Underlying(), to.Underlying()) {
		if isEmptyStruct(from) || isEmptyStruct(to) {
			return f.valueAs(c.Args[0], to) // Unit and a structure
		}
		return f.value(c.Args[0])
	}
	// string(p) and []byte(s): copies of the bytes.
	isBytes := isByteSlice
	if isString(to) && isBytes(from) {
		return "(GoString.ofSlice " + atom(f.value(c.Args[0])) + ")"
	}
	if isBytes(to) && isString(from) {
		return "(GoString.toSlice " + atom(f.value(c.Args[0])) + ")"
	}
	// string(rs), []rune(s) and string(r): UTF-8 encode and decode.
	isRune := func(ty types.Type) bool { return types.Identical(ty.Underlying(), types.Typ[types.Rune]) }
	isRunes := func(ty types.Type) bool {
		sl, ok := ty.Underlying().(*types.Slice)
		return ok && isRune(sl.Elem())
	}
	switch {
	case isString(to) && isRunes(from):
		return "(← GoString.ofRunes " + atom(f.value(c.Args[0])) + ")"
	case isRunes(to) && isString(from):
		return "(← GoString.toRunesM " + atom(f.value(c.Args[0])) + ")"
	case isString(to) && isRune(from):
		return "(← GoString.ofRuneM " + atom(f.value(c.Args[0])) + ")"
	case isString(to) && isInteger(from):
		return t.unsupported(c, "string(x) for an integer x that is not a rune (use string(rune(x)))")
	}
	if isFloat(from) || isFloat(to) {
		return f.floatConversion(c, from, to)
	}
	if !isInteger(from) || !isInteger(to) {
		return t.unsupported(c, "conversion from "+types.TypeString(from, t.qualifier)+" to "+types.TypeString(to, t.qualifier))
	}
	lt := t.leanType(to.Underlying(), c)
	if lt == t.leanType(from.Underlying(), c) {
		return f.value(c.Args[0])
	}
	return fmt.Sprintf("(conv %s : %s)", atom(f.value(c.Args[0])), lt)
}

func (f *funcCtx) compositeLit(e *ast.CompositeLit) string {
	return f.compositeLitOf(e, f.t.info.Types[e].Type)
}

// compositeLitOf translates a composite literal of type ty.
func (f *funcCtx) compositeLitOf(e *ast.CompositeLit, ty types.Type) string {
	t := f.t
	if path, name, _ := sysNamed(ty); path == "flag" && name == "FlagSet" && len(e.Elts) != 0 {
		return t.unsupported(e, "the Usage callback of flag.FlagSet")
	}
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Array:
		var elems []string
		var elemType types.Type
		if a, ok := u.(*types.Array); ok {
			elemType = a.Elem()
		} else {
			elemType = u.(*types.Slice).Elem()
		}
		pos := 0
		for _, el := range e.Elts {
			// A key is a constant index: [16]T{0: a, 4: b}.
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				k, ok := constant.Int64Val(t.info.Types[kv.Key].Value)
				if !ok || k < int64(pos) {
					return t.unsupported(el, "keys in a slice literal that are not in increasing order")
				}
				for int64(pos) < k {
					elems = append(elems, t.zero(elemType, e))
					pos++
				}
				el = kv.Value
			}
			if cl, ok := el.(*ast.CompositeLit); ok && cl.Type == nil {
				// An element with no type: {lo, hi}.
				elems = append(elems, strip(f.compositeLitOf(cl, elemType)))
			} else {
				elems = append(elems, strip(f.valueAs(el, elemType)))
			}
			pos++
		}
		if a, ok := u.(*types.Array); ok {
			if int64(len(elems)) != a.Len() {
				for int64(len(elems)) < a.Len() {
					elems = append(elems, t.zero(a.Elem(), e))
				}
			}
		}
		return fmt.Sprintf("(Slice.ofList [%s] : %s)", strings.Join(elems, ", "), t.leanType(ty, e))
	}
	if isMap(ty) {
		var pairs []string
		for _, el := range e.Elts {
			kv := el.(*ast.KeyValueExpr)
			var val string
			if isNil(t.info, kv.Value) {
				// nil of the type of the values (a function value, a pointer).
				val = f.valueAs(kv.Value, ty.Underlying().(*types.Map).Elem())
			} else {
				val = f.value(kv.Value)
			}
			pairs = append(pairs, "("+strip(f.value(kv.Key))+", "+strip(val)+")")
		}
		return fmt.Sprintf("(GoMap.ofList [%s] : %s)", strings.Join(pairs, ", "), t.leanType(ty, e))
	}
	st, ok := ty.Underlying().(*types.Struct)
	if !ok {
		return t.unsupported(e, "composite literals of "+types.TypeString(ty, t.qualifier))
	}
	lt := t.leanType(ty, e)
	if isEmptyStruct(ty) {
		return unitValue
	}
	if isBytesReader(ty) && len(e.Elts) == 0 {
		return "({ isBytes := true } : " + lt + ")" // the zero bytes.Reader (#528)
	}
	if !isBytesReader(ty) && holdsBytesReader(ty) {
		return t.unsupported(e, "a composite literal of "+types.TypeString(ty, t.qualifier)+" (it has a bytes.Reader value inside, whose zero value words its errors as bytes.Reader and the model of a struct does not keep that: use a *bytes.Reader from bytes.NewReader)")
	}
	if len(e.Elts) == 0 {
		return "({} : " + lt + ")"
	}
	var fields []string
	// fieldValue translates the value of a field: a value of an error type
	// of the package in an error field is an error.
	fieldValue := func(v ast.Expr, ft types.Type) string {
		if ft != nil {
			return f.valueAs(v, ft)
		}
		return f.value(v)
	}
	for i, el := range e.Elts {
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			id := kv.Key.(*ast.Ident)
			var ft types.Type
			if v, ok := t.info.Uses[id].(*types.Var); ok {
				ft = v.Type()
			}
			fields = append(fields, modelField(ty, id.Name)+" := "+fieldValue(kv.Value, ft))
		} else {
			fields = append(fields, modelField(ty, st.Field(i).Name())+" := "+fieldValue(el, st.Field(i).Type()))
		}
	}
	for _, fd := range fields[:len(fields)-1] {
		if strings.Contains(fd, "\n") {
			// A function literal before another field (issue #91): Lean
			// reads a field only at the column of the first field or
			// after, so each field starts a line, at the indent of the
			// body of the literal.
			ind := strings.Repeat("  ", f.curInd+2)
			return "({\n" + ind + strings.Join(fields, ",\n"+ind) + " } : " + lt + ")"
		}
	}
	return "({ " + strings.Join(fields, ", ") + " } : " + lt + ")"
}

// isErrorsNew tells if c is a call of errors.New.
func isErrorsNew(info *types.Info, c *ast.CallExpr) bool {
	return isPkgFunc(info, c, "errors", "New")
}

// isPkgFunc tells if c is a call of the function name of the package path: not
// of a method of a type of the package that has the same name.
func isPkgFunc(info *types.Info, c *ast.CallExpr, path, name string) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := info.Uses[sel.Sel].(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg().Path() == path && fn.Name() == name &&
		fn.Type().(*types.Signature).Recv() == nil
}

// instanceCall translates a call of an instance of a generic function with
// union constraints: the arguments, with no type arguments.
func (f *funcCtx) instanceCall(name string, c *ast.CallExpr, fn *types.Func) string {
	return f.dropPacked(name+f.callArgs(c, fn.Type().(*types.Signature), f.t.substType), c, fn)
}

// floatConversion translates a conversion to or from a float type
// (lean/Go2Lean/Float.lean).
func (f *funcCtx) floatConversion(c *ast.CallExpr, from, to types.Type) string {
	t := f.t
	x := atom(f.value(c.Args[0]))
	f32 := func(ty types.Type) bool { return types.Identical(ty.Underlying(), types.Typ[types.Float32]) }
	switch {
	case isFloat(from) && isFloat(to):
		switch {
		case f32(from) && !f32(to):
			return "(Float32.toFloat " + x + ")"
		case !f32(from) && f32(to):
			return "(Float.toFloat32 " + x + ")"
		}
		return x
	case isInteger(from) && isFloat(to):
		suffix := ""
		if f32(to) {
			suffix = "32"
		}
		if isSigned(from) {
			if intBits(from) != 64 {
				x = "(conv " + x + " : Int64)"
			}
			return "(Int64.toFloat" + suffix + " " + x + ")"
		}
		if intBits(from) != 64 {
			x = "(conv " + x + " : UInt64)"
		}
		return "(UInt64.toFloat" + suffix + " " + x + ")"
	case isFloat(from) && isInteger(to):
		if f32(from) {
			x = "(Float32.toFloat " + x + ")"
		}
		// Exact if the value fits in the type; else a value that the
		// model does not know (issue #145).
		lt := t.leanType(to.Underlying(), c)
		switch lt {
		case "Int64":
			return "(floatToInt " + x + ")"
		case "Int32", "Int16", "Int8", "UInt64", "UInt32", "UInt16", "UInt8":
			return "(floatTo" + lt + " " + x + ")"
		}
		return t.unsupported(c, "conversion of a float to "+types.TypeString(to, t.qualifier))
	}
	return t.unsupported(c, "conversion from "+types.TypeString(from, t.qualifier)+" to "+types.TypeString(to, t.qualifier))
}

// checkCallTypeArgs refuses a call of a generic function with a type argument
// whose zero value is not the default of its Lean type (checkTypeArg).
func (t *translator) checkCallTypeArgs(c *ast.CallExpr) {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ix.X
	case *ast.IndexListExpr:
		fun = ix.X
	}
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		fun = sel.Sel
	}
	id, ok := fun.(*ast.Ident)
	if !ok {
		return
	}
	inst, ok := t.info.Instances[id]
	if !ok {
		return
	}
	for i := 0; i < inst.TypeArgs.Len(); i++ {
		t.checkTypeArg(inst.TypeArgs.At(i), c)
	}
}

// mapFind gives the value of key k in map m, or the zero value of the value
// type: m[k] does not panic.
func (t *translator) mapFind(m, k string, mt *types.Map, at ast.Node) string {
	if t.defaultIsZero(mt.Elem()) {
		return fmt.Sprintf("(%s.find %s)", m, k)
	}
	return fmt.Sprintf("((%s.get? %s).getD %s)", m, k, atom(t.zero(mt.Elem(), at)))
}

// floatTypeArg tells if a call of a generic function has a type argument
// that has a float: the models of ==, < and the sorts do not take floats.
func (t *translator) floatTypeArg(c *ast.CallExpr) bool {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ix.X
	case *ast.IndexListExpr:
		fun = ix.X
	}
	id := identOf(fun)
	if id == nil {
		return false
	}
	inst, ok := t.info.Instances[id]
	if !ok {
		return false
	}
	for i := 0; i < inst.TypeArgs.Len(); i++ {
		if containsFloat(inst.TypeArgs.At(i), map[types.Type]bool{}) {
			return true
		}
	}
	return false
}

// containsTime tells if a type is time.Time or has one in it.
func containsTime(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Array:
		return containsTime(u.Elem(), seen)
	case *types.Named:
		if p, n, ptr := sysNamed(u); p == "time" && n == "Time" && !ptr {
			return true
		}
		if seen[u] {
			return false
		}
		seen[u] = true
		defer delete(seen, u)
		return containsTime(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsTime(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// index translates the index e of a slice element to a GoInt: an index of
// another integer type, such as a byte, is converted.
func (f *funcCtx) index(e ast.Expr) string {
	i := atom(f.value(e))
	if it := f.t.info.Types[e].Type; f.t.info.Types[e].Value == nil && f.t.leanType(it, e) != "Int64" {
		i = "(conv " + i + " : Int64)"
	}
	return i
}

// partOf gives e as a part of a slice a[lo:hi] (not of an array or a
// string, and with no max), or nil.
func (t *translator) partOf(e ast.Expr) *ast.SliceExpr {
	se, ok := ast.Unparen(e).(*ast.SliceExpr)
	if !ok || se.Slice3 {
		return nil
	}
	if ty := t.typeOf(se.X); ty == nil {
		return nil
	} else if _, ok := ty.Underlying().(*types.Slice); !ok {
		return nil
	}
	return se
}

// withSliceBase binds an effectful base once before using it for both
// the data and its implicit upper bound, or for partIdx and get (#703).
func (f *funcCtx) withSliceBase(x string, use func(string) string) val {
	if !strings.Contains(x, "←") {
		return val{s: "(← " + use(x) + ")"}
	}
	name := f.tmp("sliceBase")
	return val{s: "(← do let " + name + " := " + x + "; pure (← " + use(name) + "))"}
}

// partBounds gives the bounds of the part se of the slice whose value is x.
func (f *funcCtx) partBounds(se *ast.SliceExpr, x string) (lo, hi string) {
	lo, hi = "0", x+".len"
	if se.Low != nil {
		lo = atom(f.intIndex(se.Low))
	}
	if se.High != nil {
		hi = atom(f.intIndex(se.High))
	}
	return lo, hi
}

// partIdx gives the GoM term of the index in a of the element k of the part
// se = a[lo:hi] (Slice.partIdx): it panics as Go does for a[lo:hi][k].
func (f *funcCtx) partIdx(se *ast.SliceExpr, x string, k ast.Expr) string {
	lo, hi := f.partBounds(se, x)
	return fmt.Sprintf("%s.partIdx %s %s %s", x, lo, hi, f.index(k))
}

// seqCall translates slices.Collect(g(x)), slices.Sorted(g(x)),
// slices.SortedFunc(g(x), cmp) and slices.SortedStableFunc(g(x), cmp), where name
// is the Go function and g is a function of seq: maps.Keys, maps.Values or
// slices.Values. go2lean has no model of iter.Seq (#68), so the sequence must
// be the call g(x) itself, and the model of the pair takes x.
func (f *funcCtx) seqCall(name string, seq map[string]string, c *ast.CallExpr) string {
	t := f.t
	if len(c.Args) >= 1 {
		if in, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr); ok && len(in.Args) == 1 && !in.Ellipsis.IsValid() {
			if sel, ok := ast.Unparen(in.Fun).(*ast.SelectorExpr); ok {
				if fn, ok := t.info.Uses[sel.Sel].(*types.Func); ok && fn.Pkg() != nil {
					if lean, ok := seq[fn.Pkg().Path()+"."+fn.Name()]; ok {
						s := lean + " " + atom(f.value(in.Args[0]))
						// The cmp function of SortedFunc and SortedStableFunc.
						for _, a := range c.Args[1:] {
							if _, isFunc := t.info.Types[a].Type.Underlying().(*types.Signature); isFunc {
								s += " " + atom(f.funcRaw(a))
								continue
							}
							s += " " + atom(f.value(a))
						}
						return s
					}
				}
			}
		}
	}
	return t.unsupported(c, name+" of a sequence that is not maps.Keys(m), maps.Values(m) or slices.Values(s): go2lean has no model of iter.Seq")
}

// copyTerm translates copy(dst, src): Slice.copyInto gives the count and the new
// dst, which callWithWriteBack takes back. src can be a string. The translator
// permits it where no other slice shares the memory of dst: the checks of
// writes to a slice (checkAliasing, checkBorrows) apply to dst, and a slice
// expression in src is an error in a function that writes a slice.
func (f *funcCtx) copyTerm(c *ast.CallExpr) string {
	t := f.t
	dst := t.typeOf(c.Args[0])
	if n, ok := types.Unalias(dst).(*types.Named); ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) {
		// net.IP and the other slices of the standard library have a model that
		// the program only reads.
		return t.unsupported(c, "copy to a value of the type "+types.TypeString(dst, t.qualifier)+" of the standard library (its model is read-only)")
	}
	if _, ok := dst.Underlying().(*types.Slice); !ok {
		return t.unsupported(c, "copy to a value that is not a slice")
	}
	src := f.value(c.Args[1])
	if isString(t.typeOf(c.Args[1])) {
		src = "(GoString.toSlice " + atom(src) + ")"
	}
	return "Go2Lean.Slice.copyInto " + atom(f.value(c.Args[0])) + " " + atom(src)
}
