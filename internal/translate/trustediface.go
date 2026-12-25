package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// The model of an interface of the package (iface.go) and of `any` (dyn.go)
// is a closed sum type: it has a case only for the dynamic types that the
// translated code can put in it, as each other conversion is an error. But
// go2lean does not translate the body of a //lean:trusted function, so such
// a function can put any other value in the interface: a pointer, a generic
// struct, a type that is not a struct, a type of another package. The model
// would then take a value that no case has for one of the cases, and a
// method call would drop the effect of the real method (issue #867). So a
// trusted function cannot give an interface to the translated code: as a
// result, through a parameter that it writes, or to a function that it
// calls. It can take one.

// flow is what a trusted function does with the values of a type parameter.
type flow uint8

const (
	gives flow = 1 << iota // it gives one to the translated code
	takes                  // it gets one from there
)

// flowOf gives the flow of a value that the trusted code gives (out), or gets.
func flowOf(out bool) flow {
	if out {
		return gives
	}
	return takes
}

// walkFlow calls visit for each interface and type parameter in a value of
// type ty that a trusted function gives (out is true: a result) or gets (out
// is false: a parameter, whose own parameters it gives), with the direction of
// that part. It stops if visit gives true.
func walkFlow(ty types.Type, out bool, visit func(ty types.Type, out bool) bool) {
	type key struct {
		ty  types.Type
		out bool
	}
	seen := map[key]bool{}
	var walk func(ty types.Type, out bool) bool
	walk = func(ty types.Type, out bool) bool {
		ty = types.Unalias(ty)
		if seen[key{ty, out}] {
			return false
		}
		seen[key{ty, out}] = true
		if isTypeParam(ty) {
			return visit(ty, out)
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface:
			return visit(ty, out)
		case *types.Pointer:
			return walk(u.Elem(), out)
		case *types.Slice:
			return walk(u.Elem(), out)
		case *types.Array:
			return walk(u.Elem(), out)
		case *types.Chan:
			return walk(u.Elem(), out)
		case *types.Map:
			return walk(u.Key(), out) || walk(u.Elem(), out)
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if walk(u.Field(i).Type(), out) {
					return true
				}
			}
		case *types.Signature:
			return walk(u.Params(), !out) || walk(u.Results(), out)
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				if walk(u.At(i).Type(), out) {
					return true
				}
			}
		}
		return false
	}
	walk(ty, out)
}

// handsOut finds an interface with a closed sum type that a trusted function
// gives through a value of type ty (see walkFlow), or gives nil.
func (t *translator) handsOut(ty types.Type, out bool) (h types.Type) {
	walkFlow(ty, out, func(ty types.Type, out bool) bool {
		if out && !isTypeParam(ty) && t.closedSum(ty) {
			h = ty
		}
		return h != nil
	})
	return h
}

// paramFlow gives the flow of the type parameters in a value of type ty.
func paramFlow(ty types.Type, out bool) (fl flow) {
	walkFlow(ty, out, func(ty types.Type, out bool) bool {
		if isTypeParam(ty) {
			fl |= flowOf(out)
		}
		return false
	})
	return fl
}

// closedSum tells if the model of the interface type ty is a closed sum type
// of a package of the program: not error, whose model is open, and not an
// interface of the standard library, which has its own model.
func (t *translator) closedSum(ty types.Type) bool {
	if isAny(ty) {
		return true
	}
	n, ok := ty.(*types.Named)
	return !ok || n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())
}

// trustedValues calls visit for the type of each value that the trusted
// function fn of the package gives (out), or gets.
func (t *translator) trustedValues(fn *types.Func, visit func(ty types.Type, out bool)) {
	sig := fn.Type().(*types.Signature)
	visit(sig.Results(), true)
	for i, p := range allParams(sig) {
		// What the function writes behind a pointer, a slice or a map.
		if slices.Contains(t.inout[fn], i) {
			visit(p.Type(), true)
		}
		visit(p.Type(), false)
	}
}

// checkTrustedResult rejects a trusted function that gives an interface with
// a closed sum type to the translated code.
func (f *funcCtx) checkTrustedResult() {
	t := f.t
	var h types.Type
	t.trustedValues(t.funcObj(f.fd), func(ty types.Type, out bool) {
		if h == nil {
			h = t.handsOut(ty, out)
		}
	})
	if h != nil {
		t.closedReject(f.fd, h, "the //lean:trusted function "+f.fd.Name.Name)
	}
	// A function value of the model is in GoM: it gives one result for the same
	// arguments. The body can put a literal in it that reads an input (issue #988).
	u := t.trustedState(f.fd)
	if u == nil || !u.input {
		return
	}
	gives := false
	t.trustedValues(t.funcObj(f.fd), func(ty types.Type, out bool) {
		if res, ok := ty.(*types.Tuple); ok {
			for v := range res.Variables() {
				gives = gives || holdsFunc(v.Type())
			}
			return
		}
		gives = gives || out && holdsFunc(ty)
	})
	if gives {
		t.unsupportedFix(f.fd, "a //lean:trusted function that reads an input and gives a function value",
			"the //lean:trusted function "+f.fd.Name.Name+" reads an input (or which empty slice it has), and it can give a function value that does: a function value of the model gives the same result for the same arguments",
			"Give the values, not a function, or make the function value in code that go2lean translates.")
	}
}

func (t *translator) closedReject(at ast.Node, h types.Type, who string) {
	what := who + " can give a value of the interface " + types.TypeString(h, t.qualifier) + " to the translated code"
	t.unsupportedFix(at, what,
		what+", and the model of the interface has no case for a value such as a pointer, a generic struct or a type of another package, which the body can put in it (issue #867)",
		"Give the struct itself, and convert it to the interface in code that go2lean translates.")
}

// findHandOut finds the generic functions of the package that give a value of
// a type parameter to a trusted function, or get one from it. With an
// interface as the type argument, one that it gives is a value that the model
// does not know; with a function as the type argument, one that it gets can be
// called with such a value.
func (t *translator) findHandOut(funcs []*ast.FuncDecl) {
	t.handOut = map[*types.Func]flow{}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			var fl flow
			if docHas(fd.Doc, "//lean:trusted") {
				t.trustedValues(fn, func(ty types.Type, out bool) { fl |= paramFlow(ty, out) })
			} else {
				t.handOutUses(fd.Body, func(_ *ast.Ident, arg types.Type, out bool) { fl |= paramFlow(arg, out) })
			}
			if fl != t.handOut[fn] {
				t.handOut[fn], changed = fl, true
			}
		}
	}
}

// handOutUses calls use for each type argument of each function in n that
// findHandOut finds, of the package or of another one of the program, for each
// direction of its flow.
func (t *translator) handOutUses(n ast.Node, use func(id *ast.Ident, arg types.Type, out bool)) {
	ast.Inspect(n, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		fn, ok := t.info.Uses[id].(*types.Func)
		if !ok {
			return true
		}
		args := t.info.Instances[id].TypeArgs
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
			ty := types.Unalias(recv.Type())
			if p, ok := ty.(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if n, ok := ty.(*types.Named); ok {
				args = n.TypeArgs()
			}
		}
		if args.Len() == 0 {
			return true
		}
		fn = fn.Origin()
		fl := t.handOut[fn]
		if t.isDep(fn.Pkg()) {
			fl = t.depModelOf(fn).handOut[funcKey(fn)]
		}
		for i := 0; i < args.Len(); i++ {
			for _, out := range []bool{true, false} {
				if fl&flowOf(out) != 0 {
					use(id, args.At(i), out)
				}
			}
		}
		return true
	})
}

// checkHandOut rejects the uses in n of the functions of findHandOut with a
// type argument through which the trusted function gives an interface with a
// closed sum type.
func (t *translator) checkHandOut(n ast.Node) {
	t.handOutUses(n, func(id *ast.Ident, arg types.Type, out bool) {
		if h := t.handsOut(arg, out); h != nil {
			t.closedReject(id, h, id.Name+" with this type argument (it uses a //lean:trusted function)")
		}
	})
}
