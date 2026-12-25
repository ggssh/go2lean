package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// Values that cross into code that another package translates (issue #667).
//
// The fmt guard (checkFmtHooks) runs on the package that has the print call,
// and sees the types of that package and of its imports. A generic function
// of another package of the program, a function of it with an any, error or
// interface parameter, a function value or an interface method can print a
// value of a type that it does not see: a type of this package, which
// imports it. Its guard passes, the model of its print call drops the effect
// of the method, and a proof in this package uses that model.
//
// So the check is at the caller, which sees the type: a value whose type can
// have a Format, a GoString or a String or Error that is not pure (fmtHook)
// is rejected where it crosses into such code, whether or not that code
// prints it, as
//   - an argument for a parameter whose type is a type parameter, or holds an
//     interface, a type parameter or a function (a callback can give the
//     value back to the callee);
//   - the receiver of a method of another package whose type holds one;
//   - a type argument of a function or type of another package, and a pointer
//     to it, also in a signature or a type declaration.
//
// The callee is code of another package of the program, a function value,
// or an interface method; not a function of this package (its body is
// checked here) and not the standard library (only fmt and log print, and
// checkFmtHooks covers them).

// checkCrossHooks rejects each value in n that crosses into code of another
// package with a type that fmt can print with a method that the model drops.
func (t *translator) checkCrossHooks(n ast.Node) {
	if n == nil {
		return
	}
	ast.Inspect(n, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.Ident:
			t.checkCrossTypeArgs(x)
		case *ast.CallExpr:
			t.checkCrossCall(x)
		}
		return true
	})
}

// crossCallee tells if the target of c is code that this package does not
// check: a function or method of another package of the program, a function
// value, or a method of an interface. It gives the signature of the target
// as it is declared (with its type parameters), or nil.
func (t *translator) crossCallee(c *ast.CallExpr) (*types.Signature, string, *types.Package) {
	if tv, ok := t.info.Types[c.Fun]; ok && (tv.IsType() || tv.IsBuiltin()) {
		return nil, "", nil
	}
	fun := ast.Unparen(c.Fun)
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			if _, isIface := s.Recv().Underlying().(*types.Interface); isIface {
				sig, _ := s.Obj().Type().(*types.Signature)
				return sig, "the method " + sel.Sel.Name + " of an interface", nil
			}
		}
	}
	if fn := t.callee(c); fn != nil {
		if fn.Pkg() == nil || fn.Pkg() == t.pkg || isStdPath(fn.Pkg().Path()) || t.inert(fn) {
			return nil, "", nil
		}
		sig, _ := fn.Origin().Type().(*types.Signature)
		return sig, fn.Pkg().Name() + "." + fn.Name() + " of another package", fn.Pkg()
	}
	tv, ok := t.info.Types[c.Fun]
	if !ok || t.ownFunc(c.Fun, map[types.Object]bool{}) {
		return nil, "", nil
	}
	sig, _ := tv.Type.Underlying().(*types.Signature)
	return sig, "a function value", nil
}

// inert tells if fn is a function of inertFunc of another package.
func (t *translator) inert(fn *types.Func) bool {
	sig, ok := fn.Origin().Type().(*types.Signature)
	return ok && sig.TypeParams().Len() > 0 && fn.Pkg() != nil && fn.Pkg() != t.pkg && t.depModelOf(fn).inert[funcKey(fn)]
}

// checkCrossCall checks the arguments and the receiver of a call of code
// that this package does not check.
func (t *translator) checkCrossCall(c *ast.CallExpr) {
	sig, what, pkg := t.crossCallee(c)
	if sig == nil {
		return
	}
	if noModel := t.callNoModel(c); noModel != nil {
		// The call does not translate, whatever its arguments are, so that is
		// the error to give, once.
		n := len(t.errs)
		defer func() {
			if len(t.errs) == n {
				return
			}
			t.errs = t.errs[:n]
			noModel()
			if len(t.errs) == n {
				return // depLeftOut: the error is there already
			}
			if e := t.errs[n]; slices.ContainsFunc(t.errs[:n], func(o *Error) bool { return o.Pos == e.Pos && o.Msg == e.Msg }) {
				t.errs = t.errs[:n]
			}
		}()
	}
	params := sig.Params()
	for i, a := range c.Args {
		var pt types.Type
		switch {
		case params.Len() == 0:
			continue
		case sig.Variadic() && i >= params.Len()-1:
			pt = params.At(params.Len() - 1).Type()
			if !c.Ellipsis.IsValid() {
				if sl, ok := pt.Underlying().(*types.Slice); ok {
					pt = sl.Elem()
				}
			}
		case i < params.Len():
			pt = params.At(i).Type()
		default:
			continue
		}
		if !opensType(pt, map[types.Type]bool{}) || isNil(t.info, a) {
			continue
		}
		if at := t.info.Types[a].Type; at != nil {
			t.checkGiven(a, types.Default(at), what, pkg)
		}
	}
	// The receiver of a method of another package: its fields can hold a
	// value of this package.
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			if _, isIface := s.Recv().Underlying().(*types.Interface); !isIface {
				if fn, ok := s.Obj().(*types.Func); ok && fn.Pkg() != nil && fn.Pkg() != t.pkg && !isStdPath(fn.Pkg().Path()) {
					if opensType(s.Recv(), map[types.Type]bool{}) {
						t.crossReject(sel.X, s.Recv(), what, "the receiver", pkg)
					}
				}
			}
		}
	}
}

// allCrossErrors turns off callNoModel for the packages of this module, so that
// the tests of the guard see its errors also where the callee has no model.
// Only a test sets it.
var allCrossErrors = false

// callNoModel gives the function that records the error of the call c, if c does
// not translate since what it calls has no model: a function of another module,
// one that the model of its package leaves out (depLeftOut), or a method of an
// interface of another package. Else it gives nil, also in the body of a function
// with //lean:trusted: it can have such a call, so there the values are the error.
func (t *translator) callNoModel(c *ast.CallExpr) func() {
	fn := t.callee(c)
	switch {
	case t.trustedBody || fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || isStdPath(fn.Pkg().Path()):
		return nil
	case t.otherModule(fn.Pkg()):
		return func() { t.noModel(c, fn) }
	case allCrossErrors:
		return nil
	case types.IsInterface(recvType(fn)):
		return func() { t.unsupportedCall(c) }
	}
	if m := t.depModelOf(fn); m.err == nil && m.kept[funcKey(fn.Origin())] {
		return nil
	}
	return func() { t.depLeftOut(c.Fun, fn) }
}

// recvType gives the type of the receiver of fn, or the type of fn if it has none.
func recvType(fn *types.Func) types.Type {
	if r := fn.Type().(*types.Signature).Recv(); r != nil {
		return r.Type()
	}
	return fn.Type()
}

// checkDeclTypeArgs is checkCrossTypeArgs for d without the bodies of its
// functions: the signature of a function, or a type declaration. A value of an
// instance of a generic type can come from there alone (issue #876):
// func Go(b dep.Box[A]) { b.Show() }.
func (t *translator) checkDeclTypeArgs(d ast.Decl) {
	ast.Inspect(d, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			t.checkCrossTypeArgs(id)
		}
		_, body := n.(*ast.BlockStmt)
		return !body
	})
}

// checkCrossTypeArgs checks the type arguments of an instance of a generic
// function or type of another package.
func (t *translator) checkCrossTypeArgs(id *ast.Ident) {
	inst, ok := t.info.Instances[id]
	if !ok {
		return
	}
	obj := t.info.Uses[id]
	if obj == nil || obj.Pkg() == nil || obj.Pkg() == t.pkg || isStdPath(obj.Pkg().Path()) {
		return
	}
	if fn, ok := obj.(*types.Func); ok && t.inert(fn) {
		return
	}
	callee := obj.Pkg().Name() + "." + obj.Name() + " of another package"
	for i := 0; i < inst.TypeArgs.Len(); i++ {
		// The callee can also make a *T, with new(T) or &x, and *T can have
		// methods that T does not have (issue #869).
		arg := inst.TypeArgs.At(i)
		if t.crossReject(id, arg, callee, "a type argument", obj.Pkg()) ||
			t.crossReject(id, types.NewPointer(arg), callee, "a pointer to a type argument", obj.Pkg()) {
			return
		}
	}
}

// crossReject records the error if a value of type ty, given to code of
// another package as what, can be printed with a method that the model
// drops, and the fmt guard of pkg (the package of the callee, nil if not
// known) does not find that. The guard of pkg follows an interface to the
// types that pkg sees, so what it misses is a type that pkg does not see and
// from which fmt reaches such a method (crossHookOf). A value that holds an
// interface, a type parameter or a function can carry any type of the
// program, and so can a value with a method that gives or takes one
// (Unwrap() error); any other value has only the types that fmt reaches from
// ty.
func (t *translator) crossReject(at ast.Node, ty types.Type, callee, what string, pkg *types.Package) bool {
	var in types.Type
	var h foundHook
	visit := func(ty types.Type) bool {
		if t.seenBy(pkg, ty) {
			return false
		}
		in, h = ty, t.found(t.crossHookOf(ty))
		if h.name == "" {
			if name, why := t.textPanic(ty); name != "" {
				h = foundHook{name, ty, why}
			}
		}
		return h.name != ""
	}
	local := func(l *localType) bool {
		if t.seesPackage(pkg, l.pkg) {
			return false
		}
		in, h = l.ty, l.cross
		if h.name == "" && len(l.methods) > 0 {
			var hook string
			var holder types.Type
			t.fmtReachInside(l, t.hookWalk(l.text, map[types.Type]bool{}, &hook, &holder))
			if hook == "" && l.text {
				// Its String or Error is pure for the types that its package
				// sees, not for one that it does not see (issue #882).
				t.fmtReachInterfaces(l.textIfaces, t.insideWalk(&hook, &holder))
			}
			h = t.found(hook, holder)
		}
		if h.name == "" {
			h = l.panic
		}
		return h.name != ""
	}
	open := opensType(ty, map[types.Type]bool{}) ||
		t.fmtReach(ty, &fmtWalk{seen: map[types.Type]bool{}, visit: methodsOpen, local: func(*localType) bool { return true }})
	if !open {
		t.fmtReach(ty, &fmtWalk{seen: map[types.Type]bool{}, visit: visit, local: local})
	} else if !slices.ContainsFunc(t.methodTypes(), func(m methodType) bool { return visit(m.ty) }) {
		ls := t.depLocalTypes()
		for i := range ls {
			if local(&ls[i]) {
				break
			}
		}
	}
	if h.name == "" {
		return false
	}
	inside := ""
	if !types.Identical(in, h.holder) {
		inside = ", inside a value of type " + types.TypeString(in, t.qualifier)
	}
	t.unsupportedFix(at, "a value with a user-defined "+h.name+" method given to code of another package",
		what+" of "+callee+" has the type "+types.TypeString(ty, t.qualifier)+", which can be printed by the "+h.name+" method of "+types.TypeString(h.holder, t.qualifier)+inside+" ("+h.why+"). That code can print it with fmt, its fmt guard does not see this type, and the model of the print call does not run the method, so an effect of it (a write of a variable, a panic) is lost (issue #667)",
		"Make the "+h.name+" method pure, or pass a value of a type that has no such method (a string, the fields), or call a function of this package")
	return true
}

// crossHookOf is fmtHookOf for a type that the code that prints it does not
// see: the guard of that code misses what fmt reaches from it. A type with no
// methods gives "": it can only be in an empty interface, for which that
// guard takes each type that it sees, and a type inside it that it does not
// see counts by itself. If the type has a String or an Error, fmt calls that
// one, and it prints what is inside only for a verb that does not (%#v, %d),
// for which it calls GoString or Format alone.
func (t *translator) crossHookOf(ty types.Type) (string, types.Type) {
	ms := types.NewMethodSet(ty)
	if ms.Len() == 0 {
		return "", nil
	}
	if h := t.fmtHook(ty); h != "" {
		return h, ty
	}
	return t.fmtHookIn(ty, t.hasTextMethod(ty), map[types.Type]bool{})
}

// hasTextMethod tells if ty has a String or an Error method that fmt calls.
func (t *translator) hasTextMethod(ty types.Type) bool {
	return len(t.textMethods(ty)) > 0
}

// textMethods gives the String and the Error method of ty that fmt calls, as
// selections of a *types.Func.
func (t *translator) textMethods(ty types.Type) (out []*types.Selection) {
	for _, s := range t.fmtMethods(ty) {
		fn := s.Obj().(*types.Func)
		if (fn.Name() == "String" || fn.Name() == "Error") && isGoStringMethod(fn) {
			out = append(out, s)
		}
	}
	return out
}

// methodsOpen tells if a method of ty has a parameter or a result that can
// hold a value of any type (opensType).
func methodsOpen(ty types.Type) bool {
	ms := types.NewMethodSet(ty)
	for i := 0; i < ms.Len(); i++ {
		sig, ok := ms.At(i).Type().(*types.Signature)
		if ok && (opensType(sig.Params(), map[types.Type]bool{}) || opensType(sig.Results(), map[types.Type]bool{})) {
			return true
		}
	}
	return false
}

// opensType tells if a value of type ty can hold a value of a type that the
// code that receives it does not see: ty is, or holds, an interface, a type
// parameter or a function.
func opensType(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for i := 0; i < u.TypeArgs().Len(); i++ {
			if opensType(u.TypeArgs().At(i), seen) {
				return true
			}
		}
		return opensType(u.Underlying(), seen)
	case *types.Interface, *types.Signature:
		return true
	case *types.Pointer:
		return opensType(u.Elem(), seen)
	case *types.Slice:
		return opensType(u.Elem(), seen)
	case *types.Array:
		return opensType(u.Elem(), seen)
	case *types.Chan:
		return opensType(u.Elem(), seen)
	case *types.Map:
		return opensType(u.Key(), seen) || opensType(u.Elem(), seen)
	case *types.Tuple:
		// f(g()) with a g that has several results (issue #808).
		for i := 0; i < u.Len(); i++ {
			if opensType(u.At(i).Type(), seen) {
				return true
			}
		}
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if opensType(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// seenBy tells if the fmt guard of pkg sees the named type of ty (ty or a
// pointer to it): its package is pkg or one that pkg imports, directly or
// not. pkg nil (not known) sees nothing.
func (t *translator) seenBy(pkg *types.Package, ty types.Type) bool {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || pkg == nil || n.Obj().Pkg() == nil {
		return false
	}
	return t.seesPackage(pkg, n.Obj().Pkg())
}

// seesPackage tells if want is pkg or a package that pkg imports, directly or
// not (importsOf). pkg nil (not known) sees nothing.
func (t *translator) seesPackage(pkg, want *types.Package) bool {
	if pkg == nil {
		return false
	}
	return pkg.Path() == want.Path() || slices.ContainsFunc(t.importsOf(pkg), func(p *types.Package) bool { return p.Path() == want.Path() })
}
