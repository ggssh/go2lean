package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"path/filepath"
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
	// heap gives the functions that run in the state of their package
	// (HeapM Mem: package-level variables that change, or a marked type).
	heap map[string]bool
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
// gives what its model has. obj is a declaration of the package, whose file
// gives the directory.
func (t *translator) depModelOf(obj types.Object) *depModel {
	p := obj.Pkg()
	if m, ok := t.opts.depModels[p.Path()]; ok {
		return m
	}
	m := &depModel{}
	// Set first, so that a cycle that go list would reject cannot loop.
	t.opts.depModels[p.Path()] = m
	dir := filepath.Dir(t.fset.Position(obj.Pos()).Filename)
	srcs, err := readDir(dir)
	if err != nil {
		m.err = err
		return m
	}
	opts := Options{PkgPath: p.Path(), ModulePath: t.opts.modules[p.Path()], Dir: dir, Version: t.opts.Version, Imported: true, shared: t.opts.shared,
		exports: t.opts.exports, modules: t.opts.modules, depFuncs: t.opts.depFuncs, depDeep: t.opts.depDeep,
		depRes: t.opts.depRes, depSum: t.opts.depSum, depInputs: t.opts.depInputs, depModels: t.opts.depModels}
	dt, err := check(srcs, opts)
	if err != nil {
		m.err = err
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
	if err != nil {
		m.err = err
		return m
	}
	m.kept, m.why, m.capTaint, m.sortTaint = res.kept, res.why, res.capTaint, res.sortTaint
	m.heap = map[string]bool{}
	for fn, h := range dt.heapFuncs {
		if h {
			m.heap[funcKey(fn)] = true
		}
	}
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

// depStateUse records the error for a call of a function of another package
// that runs in the state of that package (package-level variables that it
// changes, or the heap of a marked type). The model of the caller has its own
// state, Mem, and does not carry the state of the other package, so the
// generated Lean would not build, and a state that is shared by two packages
// would have no model (issue #134).
func (t *translator) depStateUse(fn *types.Func) {
	at := ast.Node(t.cur)
	if at == nil {
		at = t.files[0]
	}
	found := false
	ast.Inspect(at, func(n ast.Node) bool {
		if found {
			return false
		}
		if id, ok := n.(*ast.Ident); ok {
			if u, ok := t.info.Uses[id].(*types.Func); ok && u.Origin() == fn.Origin() {
				at, found = id, true
				return false
			}
		}
		return true
	})
	e := &Error{Pos: t.fset.Position(at.Pos()), Kind: Unsupported, Name: "a function of another package that changes the package-level variables of that package",
		Msg: fmt.Sprintf("unsupported: %s.%s reads or changes package-level variables that a function of package %s changes, or the heap of its marked types (the state of another package is not part of this package's state; Heap.liftPackage will carry it, issue #598)",
			fn.Pkg().Name(), funcKey(fn.Origin()), fn.Pkg().Path()),
		Issue: issuePkgState}
	for _, o := range t.errs {
		if o.Pos == e.Pos && o.Msg == e.Msg {
			return
		}
	}
	t.record(e)
}
