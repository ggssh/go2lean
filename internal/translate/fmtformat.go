package translate

import (
	"go/ast"
	"go/types"
	"slices"
	"sort"
	"strings"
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
	return t.fmtHookKind(ty, false)
}

// fmtHookKind is fmtHook; with goOnly, only for Format and GoString.
func (t *translator) fmtHookKind(ty types.Type, goOnly bool) string {
	for _, s := range t.fmtMethods(ty) {
		fn := s.Obj().(*types.Func)
		switch {
		case fn.Name() == "Format" && isFormatMethod(fn):
			return "Format"
		case fn.Name() == "GoString" && isGoStringMethod(fn):
			return "GoString"
		case !goOnly && (fn.Name() == "String" || fn.Name() == "Error") && isGoStringMethod(fn):
			// fmtpure.go: fmt calls them too, and the model drops their effects.
			if why := t.textImpurity(ty, fn); why != "" {
				t.fmtWhy = fn.Name() + " method that is not pure: " + why
				return fn.Name()
			}
		}
	}
	return ""
}

// fmtMethods gives the methods of ty with a name that fmt looks for, in the
// order of its method set.
func (t *translator) fmtMethods(ty types.Type) []*types.Selection {
	if out, ok := t.fmtMethodsOf[ty]; ok {
		return out
	}
	var out []*types.Selection
	ms := types.NewMethodSet(ty)
	for i := 0; i < ms.Len(); i++ {
		if fn, ok := ms.At(i).Obj().(*types.Func); ok && slices.Contains([]string{"Error", "Format", "GoString", "String"}, fn.Name()) {
			out = append(out, ms.At(i))
		}
	}
	if t.fmtMethodsOf == nil {
		t.fmtMethodsOf = map[types.Type][]*types.Selection{}
	}
	t.fmtMethodsOf[ty] = out
	return out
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
// directly or not (importsOf), that are not the standard library, with the
// method that fmt can call and that the model drops (issues #809, #819, #843).
// The importer reads export data, which does not have each of these types, so
// they come from the model of each package (depModel).
func (t *translator) depLocalTypes() []localType {
	if t.localTypes != nil {
		return *t.localTypes
	}
	out := []localType{}
	t.localTypes = &out
	if t.opts.depModels != nil {
		for _, q := range t.importsOf(t.pkg) {
			for _, l := range t.depModelOfPkg(q).localTypes {
				l.pkg = q
				out = append(out, l)
			}
		}
	}
	t.localTypes, t.depImplementersOf = &out, nil
	return out
}

// importsOf gives the packages that p imports, directly or not, that are not
// the standard library. Export data lists only the packages that it refers
// to, not one that only a body uses (issue #845), so go list gives the rest;
// such a package has only a path and a name here.
func (t *translator) importsOf(p *types.Package) []*types.Package {
	if out, ok := t.pkgImports[p.Path()]; ok {
		return out
	}
	var out []*types.Package
	seen := map[string]bool{p.Path(): true}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		for _, q := range p.Imports() {
			if !isStdPath(q.Path()) && !seen[q.Path()] {
				seen[q.Path()] = true
				out = append(out, q)
				visit(q)
			}
		}
	}
	visit(p)
	listed := map[string]bool{}
	var list func(path string)
	list = func(path string) {
		if listed[path] {
			return
		}
		listed[path] = true
		for _, q := range t.opts.goPackages[path].Imports {
			if isStdPath(q) {
				continue
			}
			if !seen[q] {
				seen[q] = true
				out = append(out, types.NewPackage(q, t.opts.goPackages[q].Name))
			}
			list(q)
		}
	}
	if p == t.pkg && t.opts.sourcePkgPath != "" {
		list(t.opts.sourcePkgPath)
	} else {
		list(p.Path())
	}
	if t.pkgImports == nil {
		t.pkgImports = map[string][]*types.Package{}
	}
	t.pkgImports[p.Path()] = out
	return out
}

// fmtHookOf tells if fmt can call Format or GoString of a user-defined type,
// or a String or Error that is not pure, when it prints a value of type ty,
// and gives the method and the type that has it, or "" if not.
func (t *translator) fmtHookOf(ty types.Type, seen map[types.Type]bool) (hook string, holder types.Type) {
	return t.fmtHookIn(ty, false, seen)
}

// fmtHookIn is fmtHookOf; with goOnly, only for Format and GoString.
func (t *translator) fmtHookIn(ty types.Type, goOnly bool, seen map[types.Type]bool) (hook string, holder types.Type) {
	t.fmtReach(ty, t.hookWalk(goOnly, seen, &hook, &holder))
	return hook, holder
}

// hookWalk is the walk of fmtHookIn, which sets hook and holder.
func (t *translator) hookWalk(goOnly bool, seen map[types.Type]bool, hook *string, holder *types.Type) *fmtWalk {
	return &fmtWalk{seen: seen, visit: func(ty types.Type) bool {
		if *hook = t.fmtHookKind(ty, goOnly); *hook != "" {
			*holder = ty
		}
		return *hook != ""
	}, local: func(l *localType) bool {
		h := l.hook
		if goOnly {
			h = l.goHook
		}
		if h.name == "" {
			return false
		}
		*hook, *holder = h.name, h.holder
		t.fmtWhy = h.why
		return true
	}}
}

// fmtWalk is a walk of fmtReach.
type fmtWalk struct {
	seen map[types.Type]bool
	// visit gets each type that can have methods that fmt calls: a type of
	// the program with a name, or a pointer to one, and a struct with no
	// name, or a pointer to one. If it gives true, the walk stops.
	visit func(types.Type) bool
	// local is visit for each type of depLocalTypes.
	local func(*localType) bool
	// ifaces are the interfaces that the walk followed, by their method
	// names (ifaceKey).
	ifaces map[string]*types.Interface
	// inside are the keys of the interfaces that fmtReachInside followed.
	inside map[string]bool
	// done and depsDone are the interfaces whose types of the package, and
	// whose types of depLocalTypes (by ifaceKey), the walk went through to the
	// end: a second time gives nothing new.
	done     map[implementersKey]bool
	depsDone map[string]bool
}

// ifaceKey gives the method names of u.
func (t *translator) ifaceKey(u *types.Interface) string {
	if key, ok := t.ifaceKeys[u]; ok {
		return key
	}
	key := methodNames(u, (*types.Func).Name)
	if t.ifaceKeys == nil {
		t.ifaceKeys = map[*types.Interface]string{}
	}
	t.ifaceKeys[u] = key
	return key
}

// methodNames gives the names of the methods of u, sorted.
func methodNames(u *types.Interface, name func(*types.Func) string) string {
	var names []string
	for i := 0; i < u.NumMethods(); i++ {
		names = append(names, name(u.Method(i)))
	}
	sort.Strings(names)
	return strings.Join(names, ",")
}

// fmtReach is the one rule for which types fmt can reach when it prints a
// value of type ty. It gives true if visit or local of w gives true. It follows
//   - a pointer, also inside a value: fmt prints an address there, but it
//     calls the methods of the pointer;
//   - the elements of a slice and an array, and the keys and values of a map;
//   - the fields of a struct (fmtReachFields), of a generic type with its type
//     arguments;
//   - an interface or a type parameter: each type that implements it
//     (methodTypes, depLocalTypes). The package of a type of depLocalTypes
//     does not see each type that an interface inside the type can hold, so
//     the interfaces inside it are followed here too (issue #853);
//   - each result of a tuple, f(g()).
//
// It does not follow a channel or a function: fmt prints an address. Nor does
// it know what the String of a type of the standard library prints (issue
// #826).
func (t *translator) fmtReach(ty types.Type, w *fmtWalk) bool {
	ty = types.Unalias(ty)
	if w.seen[ty] {
		return false
	}
	w.seen[ty] = true
	if t.canHaveMethods(ty) && w.visit(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Tuple:
		// fmt.Println(f()) with an f that has several results (issue #808).
		for i := 0; i < u.Len(); i++ {
			if t.fmtReach(u.At(i).Type(), w) {
				return true
			}
		}
	case *types.Pointer:
		return t.fmtReach(u.Elem(), w)
	case *types.Slice:
		return t.fmtReach(u.Elem(), w)
	case *types.Array:
		return t.fmtReach(u.Elem(), w)
	case *types.Map:
		return t.fmtReach(u.Key(), w) || t.fmtReach(u.Elem(), w)
	case *types.Struct:
		return t.fmtReachFields(u, w)
	case *types.Interface:
		return t.fmtReachInterface(u, false, w)
	}
	return false
}

// fmtInterfaces gives the interfaces that fmt reaches from ty, one for each
// set of method names.
//
// The String or Error method of a type can also print or call what fmt does
// not reach, such as an unexported field, so for each type that has one, ty or
// a type that fmt reaches from it, these are the interfaces of all its fields
// (issues #870, #877). It can also get such a field of a type of its package
// with a type assertion of an interface that it holds.
func (t *translator) fmtInterfaces(ty types.Type) []*types.Interface {
	return t.walkInterfaces(func(w *fmtWalk, _ func(types.Type)) { t.fmtReach(ty, w) })
}

// textInterfaces gives the interfaces that the String and Error methods of ty
// can print: those that the receiver of the method holds. The receiver of a
// promoted method is the embedded value, not ty, so the other fields of ty do
// not count (issue #882).
func (t *translator) textInterfaces(ty types.Type) []*types.Interface {
	return t.walkInterfaces(func(_ *fmtWalk, hold func(types.Type)) {
		for _, s := range t.textMethods(ty) {
			hold(s.Obj().Type().(*types.Signature).Recv().Type())
		}
	})
}

// walkInterfaces gives the interfaces that start follows, one for each set of
// method names. start gets a walk, and a function that follows each interface
// that a type holds.
func (t *translator) walkInterfaces(start func(w *fmtWalk, hold func(types.Type))) (out []*types.Interface) {
	held := map[types.Type]bool{}
	w := &fmtWalk{seen: map[types.Type]bool{}, local: func(*localType) bool { return false }}
	var follow func(*types.Interface)
	follow = func(u *types.Interface) {
		t.fmtReachInterface(u, false, w)
		for _, m := range t.implementers(u, false) {
			heldInterfaces(m.ty, held, follow)
		}
	}
	w.visit = func(ty types.Type) bool {
		if t.hasTextMethod(ty) {
			heldInterfaces(ty, held, follow)
		}
		return false
	}
	start(w, func(ty types.Type) { heldInterfaces(ty, held, follow) })
	keys := make([]string, 0, len(w.ifaces))
	for k := range w.ifaces {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		out = append(out, w.ifaces[k])
	}
	return out
}

// heldInterfaces calls f for each interface and type parameter that a value of
// type ty can hold, in any field and through pointers.
func heldInterfaces(ty types.Type, seen map[types.Type]bool, f func(*types.Interface)) {
	ty = types.Unalias(ty)
	if seen[ty] {
		return
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Interface:
		f(u)
	case *types.Pointer:
		heldInterfaces(u.Elem(), seen, f)
	case *types.Slice:
		heldInterfaces(u.Elem(), seen, f)
	case *types.Array:
		heldInterfaces(u.Elem(), seen, f)
	case *types.Chan:
		heldInterfaces(u.Elem(), seen, f)
	case *types.Map:
		heldInterfaces(u.Key(), seen, f)
		heldInterfaces(u.Elem(), seen, f)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			heldInterfaces(u.Field(i).Type(), seen, f)
		}
	}
}

// canHaveMethods tells if ty is a type that fmtReach visits.
func (t *translator) canHaveMethods(ty types.Type) bool {
	if n, ok := ty.(*types.Named); ok {
		return t.userType(n)
	}
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
		if n, ok := ty.(*types.Named); ok {
			return t.userType(n)
		}
	}
	// An embedded field gives its methods to a struct with no name (issue #819).
	_, ok := ty.(*types.Struct)
	return ok
}

// fmtReachFields is fmtReach for the fields of a struct. fmt does not call
// a method of an unexported field, nor of a value inside it, except: package
// reflect gives access to the exported fields of a struct that is embedded,
// also if the embedded field is unexported. Only if it is a struct itself:
// fmt does not follow a pointer inside a value, and the elements of an
// embedded slice, array or map and the value of an embedded interface stay
// without access.
func (t *translator) fmtReachFields(u *types.Struct, w *fmtWalk) bool {
	for i := 0; i < u.NumFields(); i++ {
		v := u.Field(i)
		if v.Exported() {
			if t.fmtReach(v.Type(), w) {
				return true
			}
		} else if st, ok := v.Type().Underlying().(*types.Struct); ok && v.Embedded() {
			if t.fmtReachFields(st, w) {
				return true
			}
		}
	}
	return false
}

// fmtReachInterface follows an interface: any type of the program that
// implements it, as a value or through a pointer, with a name or without
// (methodTypes). For an empty interface, the named types are enough: what
// fmt calls on a struct with no name is a method of a type in it.
// A type parameter is the interface of its constraint. A generic type is
// followed by its origin (issue #659): any instantiation of it can reach
// the interface, through a type parameter, and the methods of the origin are
// those of each instantiation. With byName, the method names decide, as u is
// of the type check of another package.
func (t *translator) fmtReachInterface(u *types.Interface, byName bool, w *fmtWalk) bool {
	if w.ifaces == nil {
		w.ifaces = map[string]*types.Interface{}
		w.done = map[implementersKey]bool{}
		w.depsDone = map[string]bool{}
	}
	key := t.ifaceKey(u)
	if w.ifaces[key] == nil {
		w.ifaces[key] = u
	}
	if own := t.implementersKey(u, byName); !w.done[own] {
		for _, m := range t.implementers(u, byName) {
			if t.fmtReach(m.ty, w) {
				return true
			}
		}
		w.done[own] = true
	}
	if !w.depsDone[key] {
		for _, d := range t.depImplementers(u) {
			if w.local(d.l) || t.fmtReachInterfaces(d.ifaces, w) {
				return true
			}
		}
		w.depsDone[key] = true
	}
	return false
}

// depImplementer is a type of depLocalTypes that implements an interface.
type depImplementer struct {
	l *localType
	// ifaces are those of l.ifaces that no type before it in the list has: a
	// walk follows the interfaces with one ifaceKey one time.
	ifaces []*types.Interface
}

// depImplementers gives the types of depLocalTypes that implement u, by the
// method names.
func (t *translator) depImplementers(u *types.Interface) []depImplementer {
	ls := t.depLocalTypes()
	key := t.ifaceKey(u)
	if out, ok := t.depImplementersOf[key]; ok {
		return out
	}
	var out []depImplementer
	seen := map[string]bool{}
	for i := range ls {
		if !ls[i].implements(u) {
			continue
		}
		d := depImplementer{l: &ls[i]}
		for _, u := range ls[i].ifaces {
			if key := t.ifaceKey(u); !seen[key] {
				seen[key] = true
				d.ifaces = append(d.ifaces, u)
			}
		}
		out = append(out, d)
	}
	if t.depImplementersOf == nil {
		t.depImplementersOf = map[string][]depImplementer{}
	}
	t.depImplementersOf[key] = out
	return out
}

// implementersKey is a key of translator.implementersOf: the interface, or its
// methods if their names decide, with the package of each unexported one.
type implementersKey struct {
	u   *types.Interface
	ids string
}

func (t *translator) implementersKey(u *types.Interface, byName bool) implementersKey {
	if !byName {
		return implementersKey{u: u}
	}
	ids, ok := t.ifaceIDs[u]
	if !ok {
		ids = methodNames(u, (*types.Func).Id)
		if t.ifaceIDs == nil {
			t.ifaceIDs = map[*types.Interface]string{}
		}
		t.ifaceIDs[u] = ids
	}
	return implementersKey{ids: ids}
}

// implementers gives the types of methodTypes that fmtReachInterface follows
// for u.
func (t *translator) implementers(u *types.Interface, byName bool) []methodType {
	key := t.implementersKey(u, byName)
	if out, ok := t.implementersOf[key]; ok {
		return out
	}
	names := byName || hasTypeParam(u, map[types.Type]bool{})
	var out []methodType
	for _, m := range t.methodTypes() {
		switch {
		case u.NumMethods() == 0:
			if m.named == nil {
				continue
			}
		case names || m.named == nil || namesDecide(m.named):
			if !hasMethodsOf(m.ty, u) {
				continue
			}
		case !types.Implements(m.ty, u):
			continue
		}
		out = append(out, m)
	}
	if t.implementersOf == nil {
		t.implementersOf = map[implementersKey][]methodType{}
	}
	t.implementersOf[key] = out
	return out
}

// fmtReachInside follows the interfaces that fmt reaches from l.
func (t *translator) fmtReachInside(l *localType, w *fmtWalk) bool {
	return t.fmtReachInterfaces(l.ifaces, w)
}

// fmtReachInterfaces follows the interfaces us of a type of a dependency.
func (t *translator) fmtReachInterfaces(us []*types.Interface, w *fmtWalk) bool {
	for _, u := range us {
		if w.inside == nil {
			w.inside = map[string]bool{}
		}
		if key := t.ifaceKey(u); !w.inside[key] {
			w.inside[key] = true
			if t.fmtReachInterface(u, true, w) {
				return true
			}
		}
	}
	return false
}

// mayImplement tells if c (n or a pointer to n) implements u, or, if n is
// generic, if an instantiation of it can: it has a method of each name of u
// (the types of a method of the origin can be type parameters). A type that
// is local to a function can use the type parameters of the function (issue
// #844), so its method names decide too. So can a method of u, if u is the
// constraint of a type parameter or is written in a generic function (issue
// #871): interface{ Get() T }.
func mayImplement(c types.Type, n *types.Named, u *types.Interface) bool {
	if !namesDecide(n) && !hasTypeParam(u, map[types.Type]bool{}) {
		return types.Implements(c, u)
	}
	return hasMethodsOf(c, u)
}

// namesDecide tells if the types of the methods of n can depend on a type
// parameter: n is generic, or local to a function.
func namesDecide(n *types.Named) bool {
	o := n.Obj()
	return n.TypeParams().Len() > 0 || o.Pkg() != nil && o.Parent() != o.Pkg().Scope()
}

// hasTypeParam tells if ty can depend on a type parameter. A type that is
// local to a function counts, as it can use those of the function.
func hasTypeParam(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	has := func(ty types.Type) bool { return hasTypeParam(ty, seen) }
	switch u := ty.(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for i := 0; i < u.TypeArgs().Len(); i++ {
			if has(u.TypeArgs().At(i)) {
				return true
			}
		}
		o := u.Obj()
		return o.Pkg() != nil && o.Parent() != o.Pkg().Scope()
	case *types.Pointer:
		return has(u.Elem())
	case *types.Slice:
		return has(u.Elem())
	case *types.Array:
		return has(u.Elem())
	case *types.Chan:
		return has(u.Elem())
	case *types.Map:
		return has(u.Key()) || has(u.Elem())
	case *types.Signature:
		return has(u.Params()) || has(u.Results())
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if has(u.At(i).Type()) {
				return true
			}
		}
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if has(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Union:
		for i := 0; i < u.Len(); i++ {
			if has(u.Term(i).Type()) {
				return true
			}
		}
	case *types.Interface:
		for i := 0; i < u.NumMethods(); i++ {
			if has(u.Method(i).Type()) {
				return true
			}
		}
		for i := 0; i < u.NumEmbeddeds(); i++ {
			if has(u.EmbeddedType(i)) {
				return true
			}
		}
	}
	return false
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
				"an argument of "+fn.Pkg().Name()+"."+fn.Name()+" of type "+types.TypeString(at, t.qualifier)+" can be printed by the "+h+" method of "+types.TypeString(holder, t.qualifier)+": "+what+", and the model of the call does not run it, so an effect of the method (a write of a variable, a panic) is lost (issues #642, #643)"+t.originText(),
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
		t.fmtOrigin = nil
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
			known := false
			if !c.Ellipsis.IsValid() {
				h, holder, known = t.knownHook(a)
			}
			if !known {
				origin := t.fmtOrigin
				h, holder = t.fmtHookOf(at, map[types.Type]bool{})
				t.fmtOrigin = origin
			}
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
