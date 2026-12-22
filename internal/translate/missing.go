package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"net/url"
	"strings"
)

// The open GitHub issues that add a construct or a standard library model.
const (
	issueErrors   = 40  // the parts of errors.Is, errors.As and error types that stay
	issueClosures = 45  // closures and function values
	issueLanguage = 61  // the language constructs that stay: package-level variables that change, == nil on a slice or a function
	issueInit     = 69  // init functions that fill package-level variables
	issuePkgState = 134 // package-level variables that change
	// issueOtherModules is the issue for the Lean of a package of another
	// module: its owner ships it with the module.
	issueOtherModules = 78
)

const (
	issuesURL  = "https://github.com/kitproj/go2lean/issues"
	upgradeCmd = "go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest"
)

// modelIssues gives the open issue that adds the model of a standard library
// function ("sort.Strings") or of all the functions of a package
// ("unicode"). A function that takes a function value is in issueClosures.
var modelIssues = map[string]int{}

// unsupported records an error for a Go construct that the translator does
// not support yet, with the steps for the user.
func (t *translator) unsupported(n ast.Node, what string) string {
	return t.unsupportedIn(n, what, 0)
}

// unsupportedIn is unsupported for a construct that an open issue adds. If
// issue is 0, no issue adds it yet.
func (t *translator) unsupportedIn(n ast.Node, what string, issue int) string {
	next := "search for an issue or open one: " + issuesURL
	if issue != 0 {
		next = fmt.Sprintf("add a 👍 to its issue: %s/%d", issuesURL, issue)
	}
	pos := token.NoPos
	if n != nil {
		pos = n.Pos()
	} else if t.cur != nil {
		pos = t.cur.Pos()
	}
	return t.record(&Error{Pos: t.fset.Position(pos), Kind: Unsupported, Name: what, Issue: issue,
		Msg: fmt.Sprintf("unsupported: %s\n    Upgrade go2lean: %s. If it is still unsupported, %s", what, upgradeCmd, next)})
}

// unsupportedFix records an unsupported construct that the user can change
// now. The message gives the fix, not the upgrade, because a newer go2lean
// does not add the construct. what groups the error in go2lean needs, and
// detail names the code in the message.
func (t *translator) unsupportedFix(n ast.Node, what, detail, fix string) string {
	return t.record(&Error{Pos: t.fset.Position(n.Pos()), Kind: Unsupported, Name: what,
		Msg: fmt.Sprintf("unsupported: %s\n    %s", detail, fix)})
}

// unsupportedCall records the error for a call that the translator cannot
// translate: a call of a standard library function with no model, of a
// function value, or of a method of an interface of another package.
func (t *translator) unsupportedCall(c *ast.CallExpr) string {
	fn := t.callee(c)
	switch {
	case fn == nil:
		return t.unsupported(c, "this call of a function value (go2lean translates a call of a variable, of a function literal and of the result of a call)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync/atomic":
		return t.unsupported(c, "this call of sync/atomic (the models have Load, Store, Add, Swap and CompareAndSwap of atomic.Int32, Int64, Uint32, Uint64 and Bool as a variable or a field, and of the functions of sync/atomic with &x as the first argument: not a pointer, atomic.Value or atomic.Pointer)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "flag" && strings.HasSuffix(fn.Name(), "Var") && fn.Type().(*types.Signature).Recv() == nil:
		return t.unsupported(c, "this call of flag."+fn.Name()+" (the first argument must be &x, where x is a variable or a field: a pointer variable would need a pointer to a variable)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync" && fn.Name() == "Do":
		return t.unsupported(c, "sync.Once.Do through a pointer (the model has Do on a sync.Once variable or field)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync" && t.isSyncMapCall(c):
		return t.unsupported(c, "this call of sync.Map (the models have Load, Store, LoadOrStore, LoadAndDelete and Delete of a sync.Map variable or field: not through a pointer, and not Range, Swap, CompareAndSwap or Clear)")
	case fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()):
		return t.noModel(c, fn)
	default:
		return t.unsupported(c, "calls of methods of interfaces of other packages")
	}
}

// callee gives the function or method that c calls, or nil for a function
// value.
func (t *translator) callee(c *ast.CallExpr) *types.Func {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ix.X
	case *ast.IndexListExpr:
		fun = ix.X
	}
	var obj types.Object
	switch fun := fun.(type) {
	case *ast.Ident:
		obj = t.info.Uses[fun]
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[fun]; ok {
			if sel.Kind() != types.MethodVal {
				return nil
			}
			obj = sel.Obj()
		} else {
			obj = t.info.Uses[fun.Sel]
		}
	}
	fn, _ := obj.(*types.Func)
	return fn
}

// noModel records the error for a call of a standard library function that
// has no model, with the steps for the user.
func (t *translator) noModel(c *ast.CallExpr, fn *types.Func) string {
	name := fn.Pkg().Path() + "."
	sig := fn.Type().(*types.Signature)
	if r := sig.Recv(); r != nil {
		rt := r.Type()
		if p, ok := rt.(*types.Pointer); ok {
			rt = p.Elem()
		}
		if n, ok := rt.(*types.Named); ok {
			name += n.Obj().Name() + "."
		}
	}
	name += fn.Name()
	issue := modelIssues[name]
	if issue == 0 && sig.Recv() == nil {
		issue = modelIssues[fn.Pkg().Path()]
	}
	for i := 0; i < sig.Params().Len(); i++ {
		if _, ok := sig.Params().At(i).Type().Underlying().(*types.Signature); ok {
			issue = issueClosures
		}
	}
	if t.otherModule(fn.Pkg()) {
		return t.fromOtherModule(c, "call of "+name, name, "wrap the call in a function with //lean:trusted and a contract that states what it returns")
	}
	return t.missingModel(c, name, name, issue, "wrap the call in a function with //lean:trusted and a contract that states what it returns")
}

// missingModel records the error for a function, a type or a variable of
// the standard library, or of another package that go2lean has no model
// of. A newer go2lean can add the model, so the message gives the upgrade
// and the issue, and the workaround until then. what names it in the
// message ("type encoding/csv.Reader"), name is the full name
// ("encoding/csv.Reader"), and issue the open issue that adds its model,
// or 0.
func (t *translator) missingModel(n ast.Node, what, name string, issue int, workaround string) string {
	next := fmt.Sprintf("add a 👍 to its issue: %s", IssueURL(issue))
	if issue == 0 {
		next = fmt.Sprintf("search for its issue: %s, or open one: %s", SearchURL(name), NewIssueURL(name))
	}
	version := t.opts.Version
	if version == "" {
		version = "dev"
	}
	return t.record(&Error{Pos: t.fset.Position(n.Pos()), Kind: NoModel, Name: name, Issue: issue,
		Msg: fmt.Sprintf("%s has no model in go2lean %s\n    Until it has one, %s.\n    Upgrade go2lean: %s. If it is still missing, %s", what, version, workaround, upgradeCmd, next)})
}

// otherModule tells if p is a package of another module than the package
// that go2lean translates. go2lean translates only the packages of the
// module (8.40), and a newer go2lean does not add a model of such a
// package: its Lean has to come with the module (issue #78).
func (t *translator) otherModule(p *types.Package) bool {
	if p == nil || p == t.pkg || t.opts.ModulePath == "" {
		return false
	}
	m := t.opts.modules[p.Path()]
	return m != "" && m != t.opts.ModulePath
}

// fromOtherModule records the error for a use of a package of another
// module (see otherModule): a call, a type or a variable. what names the
// use in the message ("call of github.com/acme/lib.Parse"), name is the
// full name, and workaround is the first option of the user.
func (t *translator) fromOtherModule(n ast.Node, what, name, workaround string) string {
	return t.record(&Error{Pos: t.fset.Position(n.Pos()), Kind: OtherModule, Name: name, Issue: issueOtherModules,
		Msg: fmt.Sprintf("unsupported: %s (the package has no Lean model)\n"+
			"    go2lean does not model code from other modules. Options:\n"+
			"    - %s\n"+
			"    - copy the code you need into your module, so that go2lean translates it\n"+
			"    The library owner can ship Lean for it once go2lean supports that: %s",
			what, workaround, IssueURL(issueOtherModules))})
}

// unsupportedNamed records the error for a named type that has no Lean
// type: by the origin of its package (see missingModel and
// fromOtherModule), or the generic error for a type of the package.
func (t *translator) unsupportedNamed(at ast.Node, ty *types.Named) string {
	pkg := ty.Obj().Pkg()
	if pkg == nil || pkg == t.pkg || t.isDep(pkg) {
		return t.unsupported(at, "type "+types.TypeString(ty, t.qualifier))
	}
	name := pkg.Path() + "." + ty.Obj().Name()
	const workaround = "use the type only in functions with //lean:trusted, whose parameters and results have types that go2lean translates"
	if t.otherModule(pkg) {
		return t.fromOtherModule(at, "type "+name, name, workaround)
	}
	return t.missingModel(at, "type "+name, name, modelIssues[name], workaround)
}

// unsupportedPkgObj records the error for a variable or a function of
// another package that is not called (pkg.V, or pkg.F as a value), by the
// origin of its package. It returns false if obj is of the package or of
// another package of the program: the caller gives its own error then.
func (t *translator) unsupportedPkgObj(at ast.Node, obj types.Object) (string, bool) {
	pkg := obj.Pkg()
	if pkg == nil || pkg == t.pkg || t.isDep(pkg) {
		return "", false
	}
	name := pkg.Path() + "." + obj.Name()
	const workaround = "read it in a function with //lean:trusted and a contract that states what it returns"
	switch {
	case t.otherModule(pkg):
		return t.fromOtherModule(at, "use of "+name, name, workaround), true
	case isVar(obj):
		return t.missingModel(at, "variable "+name, name, modelIssues[name], workaround), true
	}
	return "", false
}

// isVar tells if obj is a variable.
func isVar(obj types.Object) bool {
	_, ok := obj.(*types.Var)
	return ok
}

// IssueURL gives the address of a GitHub issue of go2lean.
func IssueURL(issue int) string {
	return fmt.Sprintf("%s/%d", issuesURL, issue)
}

// SearchURL gives the address that searches the issues for the model of a
// library function.
func SearchURL(name string) string {
	return issuesURL + "?q=" + url.QueryEscape(name)
}

// NewIssueURL gives the address that opens an issue for the model of a
// library function.
func NewIssueURL(name string) string {
	return issuesURL + "/new?title=" + url.QueryEscape("Model for "+name)
}

// isSyncMapCall tells if a call is a method of sync.Map or of a pointer to it.
func (t *translator) isSyncMapCall(c *ast.CallExpr) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	tv, ok := t.info.Types[sel.X]
	if !ok {
		return false
	}
	path, name, _ := sysNamed(tv.Type)
	return path == "sync" && name == "Map"
}

// embeddedFix gives the fix for the embedded field f of the struct
// strct: a name for the field, and a use of a promoted method or field
// through it, with the names of the code (`mutex sync.Mutex`, and
// `c.mutex.Lock()` for `c.Lock()`).
func embeddedFix(f *types.Var, strct string, q types.Qualifier) string {
	field := strings.ToLower(f.Name())
	recv := strings.ToLower(strct[:1])
	if recv == field {
		recv = "x"
	}
	fix := fmt.Sprintf("give the field a name, for example `%s %s`, and go through it where the code uses its promoted methods or fields", field, types.TypeString(f.Type(), q))
	// The first exported method, or else the first exported field, of the
	// type of the field.
	promoted := ""
	elem := f.Type()
	if p, ok := elem.Underlying().(*types.Pointer); ok {
		elem = p.Elem()
	}
	mt := elem
	if !types.IsInterface(elem) {
		mt = types.NewPointer(elem)
	}
	ms := types.NewMethodSet(mt)
	for i := 0; i < ms.Len() && promoted == ""; i++ {
		if m := ms.At(i).Obj(); m.Exported() {
			promoted = m.Name() + "()"
		}
	}
	if st, ok := elem.Underlying().(*types.Struct); ok {
		for i := 0; i < st.NumFields() && promoted == ""; i++ {
			if st.Field(i).Exported() {
				promoted = st.Field(i).Name()
			}
		}
	}
	if promoted != "" {
		fix += fmt.Sprintf(" (`%s.%s.%s` for `%s.%s`)", recv, field, promoted, recv, promoted)
	}
	return fix
}
