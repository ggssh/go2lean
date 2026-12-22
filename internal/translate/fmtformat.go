package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"sort"
)

// Methods that fmt calls on its arguments (issue #642).
//
// fmt.Sprintf, fmt.Errorf, fmt.Printf, fmt.Fprintf, the log functions and
// the rest of the family call the Format(fmt.State, rune) method of an
// argument that has one (fmt.Formatter), for every verb, and the GoString
// method (fmt.GoStringer) for %#v. The model has no such call: a
// std model of a fmt function is an opaque function of its arguments, so a
// Format with an effect (a write of a variable of the package, a panic) is
// dropped, and a contract that depends on the effect can be proved false.
//
// The translator rejects a call of the family when an argument can be
// printed by a user-defined Format or GoString: a type of the package, or of
// another package that is not the standard library, whose method set has
// one. An argument of an interface type (error, any, a named interface)
// can hold any type that implements the interface, and fmt prints the
// fields of a struct, the elements of a slice, array or map, and the target
// of a pointer, calling the methods of each exported one, so each is
// followed. A program with no such method is not affected.
//
// The translator sees one package at a time: a type that another package
// defines and passes as an error, an any or a type argument to a function
// of this package is not known to it. The package that passes it checks it
// (fmtcross.go, issue #667). String and Error methods: see fmtpure.go.

// fmtPrintFamily is the functions of fmt and log whose ...any arguments are
// printed with the methods above.
var fmtPrintFamily = map[string]bool{
	"Errorf": true, "Sprintf": true, "Sprint": true, "Sprintln": true,
	"Printf": true, "Print": true, "Println": true,
	"Fprintf": true, "Fprint": true, "Fprintln": true,
	"Appendf": true, "Append": true, "Appendln": true,
	"Fatal": true, "Fatalf": true, "Fatalln": true,
	"Panic": true, "Panicf": true, "Panicln": true,
}

// isFormatMethod tells if fn is Format(fmt.State, rune) with no results.
// A type parameter in place of fmt.State or rune counts too: fn is then a
// method of a generic type (its origin), and an instantiation of the type
// can have the method of fmt (issue #659).
func isFormatMethod(fn *types.Func) bool {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Params().Len() != 2 || sig.Results().Len() != 0 || sig.Variadic() {
		return false
	}
	if !isTypeParam(sig.Params().At(0).Type()) {
		st, ok := types.Unalias(sig.Params().At(0).Type()).(*types.Named)
		if !ok || st.Obj().Pkg() == nil || st.Obj().Pkg().Path() != "fmt" || st.Obj().Name() != "State" {
			return false
		}
	}
	if isTypeParam(sig.Params().At(1).Type()) {
		return true
	}
	r, ok := types.Unalias(sig.Params().At(1).Type()).(*types.Basic)
	return ok && r.Kind() == types.Int32
}

// isGoStringMethod tells if fn is GoString() string (or String() string,
// Error() string). A type parameter in place of string counts too, as in
// isFormatMethod.
func isGoStringMethod(fn *types.Func) bool {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Params().Len() != 0 || sig.Results().Len() != 1 || sig.Variadic() {
		return false
	}
	if isTypeParam(sig.Results().At(0).Type()) {
		return true
	}
	r, ok := types.Unalias(sig.Results().At(0).Type()).(*types.Basic)
	return ok && r.Kind() == types.String
}

// isTypeParam tells if ty is a type parameter.
func isTypeParam(ty types.Type) bool {
	_, ok := types.Unalias(ty).(*types.TypeParam)
	return ok
}

// fmtHook gives the name of the method that fmt calls on a value of type ty
// (its method set) and that the model drops: "Format", "GoString", or a
// "String" or "Error" that is not pure (fmtpure.go), or "" if it has none.
func (t *translator) fmtHook(ty types.Type) string {
	ms := types.NewMethodSet(ty)
	for i := 0; i < ms.Len(); i++ {
		fn, ok := ms.At(i).Obj().(*types.Func)
		if !ok {
			continue
		}
		switch {
		case fn.Name() == "Format" && isFormatMethod(fn):
			return "Format"
		case fn.Name() == "GoString" && isGoStringMethod(fn):
			return "GoString"
		case (fn.Name() == "String" || fn.Name() == "Error") && isGoStringMethod(fn):
			// fmtpure.go: fmt calls them too, and the model drops their effects.
			if why := t.impurity(fn); why != "" {
				t.fmtWhy = fn.Name() + " method that is not pure: " + why
				return fn.Name()
			}
		}
	}
	return ""
}

// userNamedTypes gives the named types of the package and of the packages
// that it imports, directly or not, that are not the standard library
// (isStdPath: a module path need not have a dot, issue #658), in a fixed
// order. Export data does not have each type of an imported package: see
// depLocalTypes.
func (t *translator) userNamedTypes() []*types.Named {
	if t.fmtTypes != nil {
		return *t.fmtTypes
	}
	var out []*types.Named
	add := func(o types.Object) {
		if tn, ok := o.(*types.TypeName); ok && !tn.IsAlias() {
			if n, ok := tn.Type().(*types.Named); ok {
				out = append(out, n)
			}
		}
	}
	// The types of the package, local ones too.
	var objs []types.Object
	for _, o := range t.info.Defs {
		if o != nil {
			objs = append(objs, o)
		}
	}
	sort.Slice(objs, func(i, j int) bool { return objs[i].Pos() < objs[j].Pos() })
	for _, o := range objs {
		add(o)
	}
	seen := map[*types.Package]bool{t.pkg: true}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		for _, q := range p.Imports() {
			if seen[q] {
				continue
			}
			seen[q] = true
			if !isStdPath(q.Path()) {
				for _, name := range q.Scope().Names() {
					add(q.Scope().Lookup(name))
				}
			}
			visit(q)
		}
	}
	visit(t.pkg)
	t.fmtTypes = &out
	return out
}

// methodType is a type that is not an interface and that can have methods.
type methodType struct {
	ty    types.Type
	named *types.Named // ty, or what ty points to; nil for a struct with no name
}

// implements is mayImplement for m. The method names decide for a struct
// with no name, as it can have type parameters of its function.
func (m methodType) implements(u *types.Interface) bool {
	if m.named != nil {
		return mayImplement(m.ty, m.named, u)
	}
	return hasMethodsOf(m.ty, u)
}

// methodTypes gives the types that can implement an interface: the types of
// userNamedTypes and the structs with no name of the package that have
// methods, through an embedded field (issue #819), each as a value and
// through a pointer. The structs with no name of the packages that it
// imports are in depLocalTypes.
func (t *translator) methodTypes() []methodType {
	if t.fmtMethodTypes != nil {
		return *t.fmtMethodTypes
	}
	out := []methodType{}
	for _, n := range t.userNamedTypes() {
		if !types.IsInterface(n) {
			out = append(out, methodType{n, n}, methodType{types.NewPointer(n), n})
		}
	}
	for _, s := range t.unnamedStructs() {
		out = append(out, methodType{s, nil}, methodType{types.NewPointer(s), nil})
	}
	t.fmtMethodTypes = &out
	return out
}

// unnamedStructs gives the struct types with no name that the code of the
// package writes and that have methods. That is each one that a value made in
// the package can have: a struct type that has no name is written where it is
// used, or in the generic function or type that gives it.
func (t *translator) unnamedStructs() (out []*types.Struct) {
	for _, f := range t.files {
		named := map[ast.Expr]bool{}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeSpec:
				if !n.Assign.IsValid() {
					named[ast.Unparen(n.Type)] = true
				}
			case *ast.StructType:
				st, ok := t.info.Types[n].Type.(*types.Struct)
				if ok && !named[n] && types.NewMethodSet(types.NewPointer(st)).Len() > 0 {
					out = append(out, st)
				}
			}
			return true
		})
	}
	return out
}

// depLocalTypes gives the types of the packages that the package imports,
// directly or not, that are not the standard library, with the method that
// fmt can call and that the model drops (issues #809, #819, #843). The
// importer reads export data, which does not have each of these types, so
// they come from the model of each package (depModel). A package that only
// the bodies of an imported package use can be missing (issue #845).
func (t *translator) depLocalTypes() []localType {
	if t.localTypes != nil {
		return *t.localTypes
	}
	out := []localType{}
	t.localTypes = &out
	seen := map[*types.Package]bool{t.pkg: true}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		for _, q := range p.Imports() {
			if seen[q] {
				continue
			}
			seen[q] = true
			if !isStdPath(q.Path()) && t.opts.depModels != nil {
				at := token.NoPos
				if names := q.Scope().Names(); len(names) > 0 {
					at = q.Scope().Lookup(names[0]).Pos()
				}
				out = append(out, t.depModelOfPkg(q, at).localTypes...)
			}
			visit(q)
		}
	}
	visit(t.pkg)
	t.localTypes = &out
	return out
}

// fmtHookOf tells if fmt can call Format or GoString of a user-defined type
// when it prints a value of type ty, and gives the method and the type that
// has it, or "" if not.
func (t *translator) fmtHookOf(ty types.Type, seen map[types.Type]bool) (hook string, holder types.Type) {
	ty = types.Unalias(ty)
	if seen[ty] {
		return "", nil
	}
	seen[ty] = true
	if n, ok := ty.(*types.Named); ok {
		if t.userType(n) {
			if h := t.fmtHook(n); h != "" {
				return h, n
			}
		}
	}
	if t.unnamedStruct(ty) {
		// An embedded field gives its methods to it (issue #819).
		if h := t.fmtHook(ty); h != "" {
			return h, ty
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Tuple:
		// fmt.Println(f()) with an f that has several results (issue #808).
		for i := 0; i < u.Len(); i++ {
			if h, hv := t.fmtHookOf(u.At(i).Type(), seen); h != "" {
				return h, hv
			}
		}
	case *types.Pointer:
		if _, isNamed := ty.(*types.Named); !isNamed {
			if n, ok := types.Unalias(u.Elem()).(*types.Named); ok && t.userType(n) {
				if h := t.fmtHook(u); h != "" {
					return h, u
				}
			}
		}
		return t.fmtHookOf(u.Elem(), seen)
	case *types.Slice:
		return t.fmtHookOf(u.Elem(), seen)
	case *types.Array:
		return t.fmtHookOf(u.Elem(), seen)
	case *types.Map:
		if h, hv := t.fmtHookOf(u.Key(), seen); h != "" {
			return h, hv
		}
		return t.fmtHookOf(u.Elem(), seen)
	case *types.Struct:
		return t.fmtHookOfFields(u, seen)
	case *types.Interface:
		return t.fmtHookOfInterface(ty, u, seen)
	}
	return "", nil
}

// unnamedStruct tells if ty is a struct type with no name, or a pointer to one.
func (t *translator) unnamedStruct(ty types.Type) bool {
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	_, ok := ty.(*types.Struct)
	return ok
}

// fmtHookOfFields is fmtHookOf for the fields of a struct. fmt does not call
// a method of an unexported field, nor of a value inside it, except: package
// reflect gives access to the exported fields of a struct that is embedded,
// also if the embedded field is unexported. Only if it is a struct itself:
// fmt does not follow a pointer inside a value, and the elements of an
// embedded slice, array or map and the value of an embedded interface stay
// without access.
func (t *translator) fmtHookOfFields(u *types.Struct, seen map[types.Type]bool) (string, types.Type) {
	for i := 0; i < u.NumFields(); i++ {
		v := u.Field(i)
		h, hv := "", types.Type(nil)
		if v.Exported() {
			h, hv = t.fmtHookOf(v.Type(), seen)
		} else if st, ok := v.Type().Underlying().(*types.Struct); ok && v.Embedded() {
			h, hv = t.fmtHookOfFields(st, seen)
		}
		if h != "" {
			return h, hv
		}
	}
	return "", nil
}

// fmtHookOfInterface follows an interface: any type of the program that
// implements it, as a value or through a pointer, with a name or without
// (methodTypes). For an empty interface, the named types are enough: what
// fmt calls on a struct with no name is a method of a type in it.
// A type parameter is the interface of its constraint. A generic type is
// followed by its origin (issue #659): any instantiation of it can reach
// the interface, through a type parameter, and the methods of the origin are
// those of each instantiation.
func (t *translator) fmtHookOfInterface(ty types.Type, u *types.Interface, seen map[types.Type]bool) (string, types.Type) {
	for _, m := range t.methodTypes() {
		if u.NumMethods() == 0 && m.named != nil || u.NumMethods() > 0 && m.implements(u) {
			if h, hv := t.fmtHookOf(m.ty, seen); h != "" {
				return h, hv
			}
		}
	}
	return t.depLocalHook(u)
}

// depLocalHook gives the hook of a type of depLocalTypes that implements u.
func (t *translator) depLocalHook(u *types.Interface) (string, types.Type) {
	for _, l := range t.depLocalTypes() {
		if l.hook != "" && l.implements(u) {
			if l.hook == "String" || l.hook == "Error" {
				t.fmtWhy = l.why
			}
			return l.hook, l.holder
		}
	}
	return "", nil
}

// mayImplement tells if c (n or a pointer to n) implements u, or, if n is
// generic, if an instantiation of it can: it has a method of each name of u
// (the types of a method of the origin can be type parameters). A type that
// is local to a function can use the type parameters of the function (issue
// #844), so its method names decide too.
func mayImplement(c types.Type, n *types.Named, u *types.Interface) bool {
	if o := n.Obj(); n.TypeParams().Len() == 0 && (o.Pkg() == nil || o.Parent() == o.Pkg().Scope()) {
		return types.Implements(c, u)
	}
	return hasMethodsOf(c, u)
}

// hasMethodsOf tells if c has a method of each name of u.
func hasMethodsOf(c types.Type, u *types.Interface) bool {
	for i := 0; i < u.NumMethods(); i++ {
		m := u.Method(i)
		obj, _, _ := types.LookupFieldOrMethod(c, false, m.Pkg(), m.Name())
		if _, ok := obj.(*types.Func); !ok {
			return false
		}
	}
	return true
}

// userType tells if a named type is of the package or of a package that is
// not the standard library.
func (t *translator) userType(n *types.Named) bool {
	p := n.Obj().Pkg()
	if p == nil {
		return false
	}
	if p == t.pkg {
		return true
	}
	return !isStdPath(p.Path())
}

// checkFmtHooks rejects each call in n of the print family of fmt and log
// with an argument that fmt can print with a user-defined Format or
// GoString.
func (t *translator) checkFmtHooks(n ast.Node) {
	if n == nil {
		return
	}
	t.checkCrossHooks(n)
	ast.Inspect(n, func(x ast.Node) bool {
		c, ok := x.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.callee(c)
		if fn == nil || fn.Pkg() == nil || !fmtPrintFamily[fn.Name()] {
			return true
		}
		if p := fn.Pkg().Path(); p != "fmt" && p != "log" {
			return true
		}
		a, at, h, holder := t.fmtCallHook(c, fn, nil)
		if h != "" {
			what := t.fmtHookWhat(h)
			fix := "Print the fields yourself, or give the method another name or one that is not a fmt method, or print the value with a type that has no " + h + " method"
			if h == "String" || h == "Error" {
				fix = "Make the method pure (reads of its receiver and arguments, locals, and calls of strings, strconv, fmt.Sprintf and the like; no variable of the package, no write through a pointer), or format the value yourself"
			}
			t.unsupportedFix(a, "fmt."+fn.Name()+" with an argument that has a user-defined "+h+" method",
				"an argument of "+fn.Pkg().Name()+"."+fn.Name()+" of type "+types.TypeString(at, t.qualifier)+" can be printed by the "+h+" method of "+types.TypeString(holder, t.qualifier)+": "+what+", and the model of the call does not run it, so an effect of the method (a write of a variable, a panic) is lost (issues #642, #643)",
				fix)
		}
		return true
	})
}

// fmtCallHook gives the first argument of c, a call of fn of the print
// family of fmt or log, that fmt can print with a user-defined Format or
// GoString method, or with a String or Error method that is not pure
// (t.fmtWhy says why), with the type of the argument, the method and the
// type that has it; h is "" if there is none. checkFmtHooks and the purity
// rule (fmtpure.go, a print call inside a String or Error method) use it;
// hookOf, if not nil, takes the place of fmtHookOf for an argument.
func (t *translator) fmtCallHook(c *ast.CallExpr, fn *types.Func, hookOf func(ast.Expr, types.Type) (string, types.Type)) (arg ast.Expr, at types.Type, h string, holder types.Type) {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || !sig.Variadic() {
		return nil, nil, "", nil
	}
	first := sig.Params().Len() - 1
	decimal := t.namedDecimalArg(c)
	for i, a := range c.Args {
		at := t.info.Types[a].Type
		if tup, ok := at.(*types.Tuple); ok && tup.Len() > first {
			// fmt.Printf(f()), where f gives the format and the arguments:
			// the results from the first one that is printed (issue #808).
			vars := make([]*types.Var, 0, tup.Len())
			for j := first; j < tup.Len(); j++ {
				vars = append(vars, tup.At(j))
			}
			at = types.NewTuple(vars...)
		} else if i < first {
			continue
		}
		if at == nil || isNil(t.info, a) {
			continue
		}
		if c.Ellipsis.IsValid() && i == len(c.Args)-1 {
			// a... : the elements of the slice.
			if sl, ok := at.Underlying().(*types.Slice); ok {
				at = sl.Elem()
			}
		}
		at = types.Default(at)
		var h string
		var holder types.Type
		if decimal != nil {
			// Plain %d on a named integer can invoke Format but neither
			// String, Error nor GoString, regardless of their effects.
			m, _, _ := types.LookupFieldOrMethod(at, false, nil, "Format")
			if fn, ok := m.(*types.Func); ok && isFormatMethod(fn) {
				h, holder = "Format", at
			}
		} else if hookOf != nil {
			h, holder = hookOf(a, at)
		} else {
			h, holder = t.fmtHookOf(at, map[types.Type]bool{})
		}
		if h != "" {
			return a, at, h, holder
		}
	}
	return nil, nil, "", nil
}

// fmtHookWhat says what the method h that fmtCallHook found is.
func (t *translator) fmtHookWhat(h string) string {
	switch h {
	case "GoString":
		return "GoString() string (fmt.GoStringer), which fmt calls for %#v"
	case "String", "Error":
		return t.fmtWhy
	}
	return "Format(fmt.State, rune) (fmt.Formatter), which fmt calls for every verb"
}
