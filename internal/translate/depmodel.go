package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// A package can use a type or a function of another package of the program
// only if the model of that package has it (issue #146). go2lean leaves out
// of a model the declarations that nothing verified uses and that do not
// translate (see scope), and a package that does not translate has no model.
// So the translator translates each other package that a package uses, as
// gen would, and a use of a declaration that its model does not have is an
// error with the reason. Else the generated file of the package would not
// build, or would import a module that gen cannot make.

// depModel is what the model of another package of the program has.
type depModel struct {
	// err is the error of the translation of the package, if it does not
	// translate.
	err error
	// kept are the types and the functions that the model has, by name
	// (funcKey for a function).
	kept map[string]bool
	// why gives the reason that a declaration is left out, by name.
	why map[string]string
	// capTaint gives the functions that can reach a reslice (reslice.go).
	capTaint map[string]bool
	// sortTaint gives the functions that can reach a sort with a less or
	// cmp function (sortpanic.go).
	sortTaint map[string]bool
	// recTaint gives the functions that can reach a recursive function
	// (recursion.go).
	recTaint map[string]bool
	// heap gives the functions that run in the state of their package
	// (HeapM Mem: package-level variables that change, or a marked type).
	heap  map[string]bool
	mem   string
	slots map[packageSlot]string
	sync  map[string]bool
	// impure gives, for each String and Error method of the package, why it
	// is not pure, or "" (depPurity), by funcKey. Read it with fmtImpurity.
	impure map[string]string
	// panics gives methodPanic for the same methods, and varies textVaries.
	panics map[string]string
	varies map[string]string
	// clean gives the results that have no effect in any program
	// (cleanResults), stdErrWrite tells if the package can change an error of
	// the standard library (stdErrorWrites), and inert has the functions of
	// inertFunc, by funcKey.
	clean       map[string][]cleanResult
	stdErrWrite stdWrites
	inert       map[string]bool
	// stateUses is what each function can do to the state, also if the model
	// does not have it (trustedstate.go).
	stateUses map[string]*stateUse
	// inputs are the functions that run in GoIO, by funcKey, and embeds are the
	// types of embedded fields and the types that have one, by typeKey
	// (translator.embeds).
	inputs, embeds map[string]bool
	// handOut gives the functions of findHandOut (trustediface.go).
	handOut map[string]flow
	// consts are the package-level variables that the model has as
	// constants (no package of the module changes them, issue #721), and
	// sentinels gives, for the ones of them that are sentinel errors, their
	// identity, as the model of the package has it (sentinelID: the import
	// path and the name, issue #776).
	consts    map[string]bool
	sentinels map[string]string
	// varWhy gives the reason that a package-level variable is not a
	// constant of the model, by name.
	varWhy map[string]string
	// localTypes are the named types of the package, also those local to a
	// function, and its structs with no name (issues #809, #819, #843). A
	// value of a type that the importer of the package does not see can
	// reach it in an interface.
	localTypes []localType
}

// localType is a type of another package, or a pointer to one. Its importers
// may not see it: a type local to a function, a struct with no name, or an
// unexported type.
type localType struct {
	ty     types.Type
	pkg    *types.Package // its package, as the importer has it
	hook   foundHook      // fmtHookOf
	goHook foundHook      // fmtHookIn, only Format and GoString
	cross  foundHook      // crossHookOf
	text   bool           // it has a String or an Error (crossHookOf)
	// ifaces are the interfaces inside it (fmtInterfaces). A package that
	// uses the type can put a value of a type of its own in one.
	ifaces []*types.Interface
	// textIfaces are the ones that its String or Error can print
	// (textInterfaces).
	textIfaces []*types.Interface
	// errWhy is why its method Error() string is not pure, or "" if it is or
	// if it has none (errorPurity), and errDropped tells if the model does not
	// have the method (errorDropped).
	errWhy     string
	errDropped bool
	// panic is textPanic.
	panic   foundHook
	methods map[string]bool // the names of the methods of ty
	unknown bool            // the types are not known: it can implement any interface
}

// foundHook is a method that fmt calls on a value, or on a value inside it
// (issue #816), and that the model drops, or has the name "" if none.
type foundHook struct {
	name   string
	holder types.Type // the type that has the method
	why    string     // why the model drops it
}

// found gives the foundHook of a method that fmtHookOf or the like gave.
func (t *translator) found(name string, holder types.Type) foundHook {
	switch name {
	case "":
		return foundHook{}
	case "String", "Error":
		return foundHook{name, holder, t.fmtWhy}
	}
	return foundHook{name, holder, "it has a Format or GoString method"}
}

// unknownLocalTypes stands for the types of package p that its importers do
// not see, if go2lean cannot find them: any of them can have a String that is not
// pure, and can implement any interface.
func unknownLocalTypes(p *types.Package, why string) []localType {
	ty := types.NewNamed(types.NewTypeName(token.NoPos, p, "(a type that only its package sees)", nil), types.NewStruct(nil, nil), nil)
	h := foundHook{"String", ty, "go2lean does not know the types that only package " + p.Path() + " sees (" + why + ")"}
	return []localType{{ty: ty, hook: h, goHook: h, cross: h, errWhy: h.why, errDropped: true, panic: h, unknown: true}}
}

// implements tells if l has each method of u. The names decide, as the type
// is of another type check.
func (l localType) implements(u *types.Interface) bool {
	for i := 0; i < u.NumMethods() && !l.unknown; i++ {
		if !l.methods[u.Method(i).Name()] {
			return false
		}
	}
	return true
}

// findLocalTypes gives the types of the package of dt, for its importers
// (issues #809, #819). Export data has no type that is local to a function
// and no struct with no name, and it has an unexported type only if something
// exported, or a body that can be inlined, uses it (issue #843). So each type
// is here, also one that an importer sees. err is the error of the
// translation of the package.
func (dt *translator) findLocalTypes(err error) (out []localType) {
	defer func() {
		if r := recover(); r != nil {
			out = unknownLocalTypes(dt.pkg, dt.internalError(r).Error())
		}
	}()
	for _, m := range dt.methodTypes() {
		if m.named != nil && m.named.Obj().Pkg() != dt.pkg {
			continue
		}
		l := localType{ty: m.ty, methods: map[string]bool{}}
		l.hook = dt.found(dt.fmtHookOf(m.ty, map[types.Type]bool{}))
		l.goHook = dt.found(dt.fmtHookIn(m.ty, true, map[types.Type]bool{}))
		l.cross = dt.found(dt.crossHookOf(m.ty))
		l.text = dt.hasTextMethod(m.ty)
		l.ifaces = dt.fmtInterfaces(m.ty)
		l.textIfaces = dt.textInterfaces(m.ty)
		if l.errWhy = dt.errorPurity(m.ty); l.errWhy != "" {
			l.errDropped = err != nil || dt.errorDropped(m)
		}
		if name, why := dt.textPanic(m.ty); name != "" {
			l.panic = foundHook{name, m.ty, why}
		}
		ms := types.NewMethodSet(m.ty)
		for i := 0; i < ms.Len(); i++ {
			l.methods[ms.At(i).Obj().Name()] = true
		}
		out = append(out, l)
	}
	return out
}

// keptNames gives the types and the functions of a translation, by name.
func (t *translator) keptNames(res *Result, named []*types.TypeName) map[string]bool {
	kept := map[string]bool{}
	for _, tn := range res.Structs {
		kept[tn.Name()] = true
	}
	for _, tn := range named {
		kept[tn.Name()] = true
	}
	for _, f := range res.Funcs {
		kept[funcKey(f.Obj)] = true
	}
	for fn := range t.leanDefs {
		kept[funcKey(fn)] = true
	}
	return kept
}

// whyNames gives the reasons that declarations are left out, by name.
func (t *translator) whyNames() map[string]string {
	why := map[string]string{}
	for obj, w := range t.scope.why {
		if f, ok := obj.(*types.Func); ok {
			why[funcKey(f)] = w
		} else {
			why[obj.Name()] = w
		}
	}
	return why
}

// depModelOf translates another package of the program, once in a run, and
// gives what its model has. obj is a declaration of the package.
func (t *translator) depModelOf(obj types.Object) *depModel {
	return t.depModelOfPkg(obj.Pkg())
}

// forFmt sets what the fmt guard of the importers needs to know of the
// functions of the package of dt. The source decides, so it does not matter if
// the model has them.
func (m *depModel) forFmt(dt *translator) {
	m.impure = dt.depPurity()
	m.panics = dt.depTextMethods(dt.methodPanic)
	m.varies = dt.depTextMethods(dt.textVaries)
	m.clean = dt.cleanResults()
	m.stdErrWrite = dt.stdErrorWrites()
	m.inert = map[string]bool{}
	dt.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if dt.inertFunc(fd, fn) {
			m.inert[funcKey(fn)] = true
		}
	})
}

// errOtherModule is depModel.err for a package of another module.
var errOtherModule = errors.New("go2lean does not translate the code of another module")

// depFacts is what the analysis of the body of a trusted function needs to know
// of another package of the program. Unlike a depModel, it does not need the
// translation of the package: depInOut analyses each package that the program
// calls, also of other modules, and to translate what those import would take
// minutes (issue #934).
type depFacts struct {
	// leaky tells if the package has a method that translator.leaky tells of.
	leaky bool
	// noMemError tells that the package declares no error type with memory in it
	// (translator.ownMemError). It is false if this is not known.
	noMemError bool
	// noErrorsMade is the same for translator.makesErrors.
	noErrorsMade bool
	onlyCalls    map[string][]bool // the function parameters that a function only calls (translator.onlyCalls)
}

// factsKey is a key of Options.depFacts: an import path, and whether the
// package is of another module than the one that asks (Options.source).
type factsKey struct {
	path   string
	source bool
}

// findFacts gives the depFacts of the package. Of a package of another module
// (Options.source) it does not give leaky and onlyCalls.
func (t *translator) findFacts() (d *depFacts) {
	defer func() {
		if r := recover(); r != nil {
			d = &depFacts{leaky: true} // not known
		}
	}()
	d = &depFacts{noMemError: !t.ownMemError(), noErrorsMade: !t.makesErrors(), onlyCalls: map[string][]bool{}}
	if t.opts.source {
		return d
	}
	if t.paramUses == nil {
		t.findParamUses()
	}
	d.leaky = slices.ContainsFunc(t.allMethods(), t.leaky)
	t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) {
		t.onlyCalls(fn, 0)
		d.onlyCalls[funcKey(fn)] = t.callsOnly[fn]
	})
	return d
}

// depFactsOf gives the depFacts of p, a package of the program, computed once in
// a run. It has nothing if go2lean cannot read or type-check the package.
func (t *translator) depFactsOf(p *types.Package) *depFacts {
	opts := t.depOptions(p)
	key := factsKey{p.Path(), opts.source}
	if d := t.opts.depFacts[key]; d != nil {
		return d
	}
	d := &depFacts{}
	// Set first, so that a cycle that go list would reject cannot loop.
	t.opts.depFacts[key] = d
	if srcs, err := t.opts.readPackage(p.Path()); err == nil {
		if dt, err := check(srcs, opts); err == nil {
			d = dt.findFacts()
			t.opts.depFacts[key] = d
		}
	}
	return d
}

// depOptions gives the options of the translation of another package of the
// program.
func (t *translator) depOptions(p *types.Package) Options {
	opts := Options{PkgPath: p.Path(), sourcePkgPath: p.Path(), ModulePath: t.opts.modules[p.Path()], Dir: t.opts.goPackages[p.Path()].Dir, Version: t.opts.Version, Imported: true, shared: t.opts.shared,
		exports: t.opts.exports, modules: t.opts.modules, goPackages: t.opts.goPackages, settings: t.opts.settings, depFuncs: t.opts.depFuncs, depDeep: t.opts.depDeep, depGrow: t.opts.depGrow,
		depRes: t.opts.depRes, depSum: t.opts.depSum, depPairs: t.opts.depPairs, depInputs: t.opts.depInputs, depModels: t.opts.depModels, depFacts: t.opts.depFacts}
	if opts.rootModule = t.opts.rootModule; opts.rootModule == "" {
		opts.rootModule = t.opts.ModulePath
	}
	opts.source = opts.rootModule != "" && opts.ModulePath != "" && opts.ModulePath != opts.rootModule
	return opts
}

// depModelOfPkg is depModelOf for the package p.
func (t *translator) depModelOfPkg(p *types.Package) *depModel {
	if m, ok := t.opts.depModels[p.Path()]; ok {
		return m
	}
	m := &depModel{}
	// Set first, so that a cycle that go list would reject cannot loop.
	t.opts.depModels[p.Path()] = m
	// fail is for a package that go2lean cannot read or type-check. Go can
	// compile it, so its types that this package does not see can still
	// reach a print call.
	fail := func(err error) *depModel {
		m.err = err
		m.localTypes = unknownLocalTypes(p, err.Error())
		m.stdErrWrite = stdWrites{inside: true, vars: true}
		return m
	}
	srcs, err := t.opts.readPackage(p.Path())
	if err != nil {
		return fail(err)
	}
	opts := t.depOptions(p)
	dt, err := check(srcs, opts)
	if err != nil {
		return fail(err)
	}
	if opts.source {
		// No model has code of another module (missing.go), but fmt can call
		// its String and Error methods.
		m.err = errOtherModule
		m.localTypes = dt.findLocalTypes(m.err)
		m.forFmt(dt)
		return m
	}
	res, err := func() (res *Result, err error) {
		defer func() {
			if r := recover(); r != nil {
				res, err = nil, dt.internalError(r)
			}
		}()
		return dt.run()
	}()
	m.localTypes = dt.findLocalTypes(err)
	m.sync = map[string]bool{}
	for fn := range dt.syncFuncs {
		m.sync[funcKey(fn)] = true
	}
	m.stateUses = map[string]*stateUse{}
	for fn, u := range dt.stateUses {
		m.stateUses[funcKey(fn)] = u
	}
	m.inputs, m.embeds = map[string]bool{}, map[string]bool{}
	for fn := range dt.inputs {
		m.inputs[funcKey(fn)] = true
	}
	for _, fn := range dt.allMethods() {
		if n := recvNamed(fn.Type().(*types.Signature)); n != nil && dt.embeds(n) {
			m.embeds[typeKey(n.Obj())] = true
		}
	}
	if key := (factsKey{path: p.Path()}); t.opts.depFacts[key] == nil {
		t.opts.depFacts[key] = dt.findFacts()
	}
	for obj := range dt.embeddedTypes() {
		m.embeds[typeKey(obj)] = true
	}
	m.handOut = map[string]flow{}
	for fn, fl := range dt.handOut {
		m.handOut[funcKey(fn)] = fl
	}
	m.heap = map[string]bool{}
	for fn, h := range dt.heapFuncs {
		if h {
			m.heap[funcKey(fn)] = true
		}
	}
	// Why a variable is not a constant, also if the package does not
	// translate (its reason is then the one to give for the variable).
	m.varWhy = map[string]string{}
	for obj := range dt.stateVars {
		m.varWhy[obj.Name()] = "a function of its package changes it (issue #134)"
	}
	for name := range dt.extWrites {
		w := dt.extWrites[name]
		m.varWhy[name] = "another package of the module can write it (" + w.what + " at " + w.pos.String() + ", issue #721)"
	}
	m.err = err
	m.forFmt(dt)
	if err != nil {
		return m
	}
	m.kept, m.why, m.capTaint, m.sortTaint, m.recTaint = res.kept, res.why, res.capTaint, res.sortTaint, res.recTaint
	m.consts, m.sentinels = map[string]bool{}, map[string]string{}
	for obj, l := range dt.pkgVarNames {
		if strings.Contains(res.Gen, "def "+l+" :") {
			m.consts[obj.Name()] = true
			if dt.sentinels[obj] {
				m.sentinels[obj.Name()] = dt.sentinelID(obj)
			}
		}
	}
	m.mem, m.slots = res.MemName, dt.packageSlots
	return m
}

// depLeftOut tells if obj, a type or a function of another package of the
// program, is not in the model of its package. Then it records the error at
// at, or at the declaration that is translated if at is nil.
func (t *translator) depLeftOut(at ast.Node, obj types.Object) bool {
	key := obj.Name()
	if f, ok := obj.(*types.Func); ok {
		f = f.Origin()
		if recv := f.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return false // not a declaration of the model (an error elsewhere)
		}
		key = funcKey(f)
		obj = f
	}
	m := t.depModelOf(obj)
	if m.err == nil && m.kept[key] {
		return false
	}
	if at == nil {
		at = t.cur
	}
	if at == nil {
		at = t.files[0]
	}
	// The place of the use, if the node names obj.
	found := false
	ast.Inspect(at, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if found {
			return false
		}
		if !ok {
			return true
		}
		u := t.info.Uses[id]
		if f, ok := u.(*types.Func); ok {
			u = f.Origin()
		}
		if u != nil && u.Pkg() != nil && u.Pkg().Path() == obj.Pkg().Path() && u.Name() == obj.Name() {
			if f, ok := u.(*types.Func); !ok || funcKey(f) == key {
				at, found = id, true
				return false
			}
		}
		return true
	})
	name := obj.Pkg().Name() + "." + key
	path := obj.Pkg().Path()
	var what string
	switch {
	case m.err != nil:
		first, _, _ := strings.Cut(m.err.Error(), "\n")
		what = fmt.Sprintf("%s is in package %s, which does not translate (%s)", name, path, first)
	case m.why[key] != "":
		what = fmt.Sprintf("%s is left out of the model of package %s (%s)", name, path, m.why[key])
	default:
		what = fmt.Sprintf("%s is not in the model of package %s", name, path)
	}
	e := &Error{Pos: t.fset.Position(at.Pos()), Kind: Unsupported, Name: "a type or a function that the model of another package leaves out",
		Msg: fmt.Sprintf("unsupported: %s\n    Make it translate in package %s, or use it only in the bodies of functions with //lean:trusted, whose parameters and results have types that go2lean translates",
			what, obj.Pkg().Name())}
	// One error for each place: leanType can see a place more than once.
	for _, o := range t.errs {
		if o.Pos == e.Pos && o.Msg == e.Msg {
			return true
		}
	}
	t.record(e)
	return true
}

// depVar gives the Lean name of v, a package-level variable of another
// package of the program, if the model of that package has it as a
// constant (no package of the module changes it, issue #721), and its
// identity if it is a sentinel error. Else it records the error at at and
// gives ok false.
func (t *translator) depVar(at ast.Node, v *types.Var) (lean, id string, sentinel, ok bool) {
	lean, id, why := t.depVarOf(v)
	if why != "" {
		t.unsupportedFix(at, "a variable of another package that is not a constant of its model", why, depVarFix(v))
		return "", "", false, false
	}
	return lean, id, id != "", true
}

// depVarFix is the fix for a use of v, a variable of another package that
// is not a constant of its model.
func depVarFix(v *types.Var) string {
	return "Read it through a function of package " + v.Pkg().Name() + ", or use it only in the bodies of functions with //lean:trusted"
}

// depVarOf is depVar without the error: why says why v is not a constant
// of the model of its package, or is "".
func (t *translator) depVarOf(v *types.Var) (lean, id, why string) {
	p := v.Pkg()
	m := t.depModelOf(v)
	if m.err == nil && m.consts[v.Name()] {
		t.useDep(p)
		lean = t.depModule(p) + "." + leanName(v.Name())
		// The identity is the one of the model of the package, so both
		// models agree (issue #776).
		return lean, m.sentinels[v.Name()], ""
	}
	name := p.Name() + "." + v.Name()
	switch {
	case m.varWhy[v.Name()] != "":
		return "", "", fmt.Sprintf("the variable %s is not a constant of the model of package %s: %s", name, p.Path(), m.varWhy[v.Name()])
	case m.err != nil:
		first, _, _ := strings.Cut(m.err.Error(), "\n")
		return "", "", fmt.Sprintf("%s is in package %s, which does not translate (%s)", name, p.Path(), first)
	case m.why[v.Name()] != "":
		return "", "", fmt.Sprintf("%s is left out of the model of package %s (%s)", name, p.Path(), m.why[v.Name()])
	}
	return "", "", fmt.Sprintf("the variable %s is not a constant of the model of package %s (its value is not one that go2lean translates)", name, p.Path())
}
