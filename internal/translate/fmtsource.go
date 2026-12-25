package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Where the value of an interface comes from (issue #930).
//
// The fmt guard takes an argument of type error as any type of the program
// that implements error. A program that imports a large library then has an
// Error method somewhere that is not pure, and each fmt.Errorf("...: %w", err)
// of it is rejected, though err comes from os.Stat. So the guard first looks
// for the values that the argument can be: sources gives each concrete type of
// them, or says that it does not know. Then only these types count.
//
// It follows, in one function declaration with its function literals:
//   - nil, and an expression of a concrete type;
//   - a conversion to an interface;
//   - a local variable, by the last assignment before the use (lastValue,
//     fmtlast.go), or by each assignment to it (localUses) if that one is not
//     known;
//   - a call of a function or a method (not of an interface) of the program,
//     by its return statements (resultSources). A function of another package
//     has its answer from the analysis of that package (depModel.clean): each
//     value that it gives is nil, or one that has no effect in any program;
//   - errors.New, errors.Join and fmt.Errorf, by their arguments, and a call
//     of cleanStd, whose errors have only types of the standard library;
//   - a receive from a local channel, by its sends (fmtchan.go);
//   - filepath.Walk and WalkDir of a function literal, by its return
//     statements;
//   - a variable of the standard library of type error (io.EOF), if neither
//     the package nor one that it imports writes such a variable
//     (stdErrorWrites), and a variable of the package with a value of errors.New
//     that nothing changes.
//
// All else is not known: a parameter, a field, an element, a call of an
// interface method or of a function value, a type assertion.
type sources struct {
	types []types.Type
}

// srcMode says what a value is used for.
type srcMode bool

const (
	// srcPrint: fmt prints it. The error of fmt.Errorf has its text, and
	// printing it calls no method of the errors that it wraps.
	srcPrint srcMode = false
	// srcGive: other code gets it, which can unwrap it.
	srcGive srcMode = true
)

// resKey is a result of a function, for one mode.
type resKey struct {
	fn     *types.Func
	i      int
	mode   srcMode
	shared bool
}

// srcWalk is one computation of sources. seen has the variables and the
// results that it follows already: they add nothing the second time.
type srcWalk struct {
	t       *translator
	mode    srcMode
	seenVar map[types.Object]bool
	seenUse map[useKey]bool
	seenRes map[resKey]bool
	out     sources
	// need is what the values need of the program.
	need    srcNeed
	unknown ast.Expr // the first expression with unknown values
	// shared tells that other code can have the value that the walk follows.
	shared bool
}

// useKey is an assignment that gives the value of a variable at a use
// (lastValue), for one value of shared.
type useKey struct {
	e      ast.Expr
	i      int
	shared bool
}

// srcNeed is what must hold in the program, so that the errors of the standard
// library in the values have only types of the standard library inside.
type srcNeed uint8

const (
	// srcUnknown: go2lean does not know the values.
	srcUnknown srcNeed = iota
	// srcFree: nothing. The values have no such error.
	srcFree
	// srcVars: no code writes an error variable of the standard library. No
	// other code has such an error (lastValue), or it is one of a variable with
	// no interface inside, which no write can put a value of the program in.
	srcVars
	// srcErrors: also, no code writes an error of the standard library
	// (stdErrorWrites).
	srcErrors
)

// holds tells if n holds for the package and those that it imports.
func (t *translator) holds(n srcNeed) bool {
	switch n {
	case srcFree:
		return true
	case srcVars:
		return !t.programWritesStd().vars
	case srcErrors:
		return !t.programWritesStd().inside
	}
	return false
}

// needs adds n to what the values need.
func (w *srcWalk) needs(n srcNeed) bool {
	w.need = max(w.need, n)
	return true
}

// cleanStd is the functions of the standard library whose error has only
// types of the standard library inside, by name: each takes only basic types
// and slices of them, so it gets no value of the program, and it uses no
// variable that the program can set to code of its own (net.DefaultResolver,
// http.DefaultClient). TestCleanStd checks the signatures.
var cleanStd = map[string]bool{}

func init() {
	for pkg, names := range map[string][]string{
		"os": {"Chdir", "Chmod", "Chown", "Create", "CreateTemp", "Executable", "Getwd", "Hostname", "Lchown", "Link", "Lstat", "Mkdir",
			"MkdirAll", "MkdirTemp", "Open", "OpenFile", "ReadDir", "ReadFile", "Readlink", "Remove", "RemoveAll", "Rename", "Setenv",
			"Stat", "Symlink", "Truncate", "Unsetenv", "UserCacheDir", "UserConfigDir", "UserHomeDir", "WriteFile"},
		"path/filepath": {"Abs", "EvalSymlinks", "Glob", "Match", "Rel"},
		"path":          {"Match"},
		"strconv":       {"Atoi", "ParseBool", "ParseComplex", "ParseFloat", "ParseInt", "ParseUint", "Unquote", "UnquoteChar", "QuotedPrefix"},
		"time":          {"LoadLocation", "Parse", "ParseDuration"},
		"net/url":       {"JoinPath", "Parse", "ParseQuery", "ParseRequestURI", "PathUnescape", "QueryUnescape"},
		"net":           {"ParseCIDR", "ParseMAC", "SplitHostPort"},
		"encoding/hex":  {"DecodeString"},
		"regexp":        {"Compile", "CompilePOSIX", "MatchString"},
		"errors":        {"New"},
	} {
		for _, n := range names {
			cleanStd[pkg+"."+n] = true
		}
	}
}

// sharedStd is the functions of cleanStd that can give an error that the standard
// library keeps, for another call, and that has an interface inside: os.Executable
// gives the *PathError of one os.Getwd on some systems. (Others give a variable
// such as strconv.ErrSyntax, which has only a string inside.)
var sharedStd = map[string]bool{"os.Executable": true}

// sources gives the concrete types of the values that e, an expression of the
// body of a function of the package, can have, and ok if it knows all of them.
// shared tells that other code has the values after this use of them.
func (t *translator) sources(e ast.Expr, mode srcMode, shared bool) ([]types.Type, bool) {
	w := t.newSrcWalk(mode)
	w.shared = shared
	ok := w.expr(e) && t.holds(w.need)
	return w.out.types, ok
}

func (t *translator) newSrcWalk(mode srcMode) *srcWalk {
	return &srcWalk{t: t, mode: mode, seenVar: map[types.Object]bool{}, seenUse: map[useKey]bool{}, seenRes: map[resKey]bool{}, need: srcFree}
}

// knownHook is fmtHookOf for the expression e of an interface type, if
// sources knows its values: known is false if not. A value of a type of this
// package can hold an interface, which fmtHookOf follows as always.
func (t *translator) knownHook(e ast.Expr) (hook string, holder types.Type, known bool) {
	if !t.isInterfaceExpr(e) {
		return "", nil, false
	}
	w := t.newSrcWalk(srcPrint)
	if !w.expr(e) || !t.holds(w.need) {
		if w.unknown != ast.Unparen(e) {
			t.fmtOrigin = w.unknown
		}
		return "", nil, false
	}
	tys := w.out.types
	for _, ty := range tys {
		if h, holder := t.fmtHookOf(ty, map[types.Type]bool{}); h != "" {
			return h, holder, true
		}
	}
	return "", nil, true
}

// isInterfaceExpr tells if e is a value of an interface type (not a type
// parameter).
func (t *translator) isInterfaceExpr(e ast.Expr) bool {
	tv := t.info.Types[e]
	return tv.IsValue() && !isNil(t.info, e) && !isTypeParam(tv.Type) && types.IsInterface(tv.Type)
}

// expr adds the types of the values of e, and gives false if it does not know
// them.
func (w *srcWalk) expr(e ast.Expr) bool {
	e = ast.Unparen(e)
	return w.known(e, w.exprTypes(e))
}

// known gives ok, and keeps e, the first expression with unknown values, for the
// message of the error (originText).
func (w *srcWalk) known(e ast.Expr, ok bool) bool {
	if !ok && w.unknown == nil {
		w.unknown = e
	}
	return ok
}

// originText names t.fmtOrigin, the expression from which an argument of a print
// can have a value that go2lean does not know (issue #1048).
func (t *translator) originText() string {
	e := t.fmtOrigin
	if e == nil {
		return ""
	}
	text := types.ExprString(e)
	if c, ok := e.(*ast.CallExpr); ok {
		text = types.ExprString(c.Fun) + "(...)"
	}
	return " (go2lean does not know which values " + text + " gives, at " + t.filePos(e.Pos()) + ", so each type of the program counts)"
}

// exprTypes is expr for e without parentheses.
func (w *srcWalk) exprTypes(e ast.Expr) bool {
	t := w.t
	if isNil(t.info, e) {
		return true
	}
	tv, ok := t.info.Types[e]
	if id, isIdent := e.(*ast.Ident); isIdent && !ok {
		if o := t.info.ObjectOf(id); o != nil {
			tv.Type, ok = o.Type(), true
		}
	}
	if !ok || tv.Type == nil || tv.IsType() {
		return false
	}
	if _, isTuple := tv.Type.(*types.Tuple); isTuple {
		return false
	}
	if !types.IsInterface(tv.Type) {
		if hasTypeParam(tv.Type, map[types.Type]bool{}) {
			return false
		}
		if stdHides(tv.Type, map[types.Type]bool{}) {
			return false
		}
		w.out.types = append(w.out.types, types.Default(tv.Type))
		return true
	}
	if isTypeParam(tv.Type) {
		return false
	}
	switch e := e.(type) {
	case *ast.Ident:
		return w.use(e)
	case *ast.SelectorExpr:
		if t.info.Selections[e] == nil {
			return w.object(t.info.Uses[e.Sel]) // io.EOF
		}
	case *ast.CallExpr:
		if ftv := t.info.Types[e.Fun]; ftv.IsType() && len(e.Args) == 1 {
			return w.expr(e.Args[0])
		}
		return w.call(e, 0)
	case *ast.UnaryExpr:
		if e.Op == token.ARROW {
			return w.received(e.X)
		}
	}
	return false
}

// stdHides tells if a value of type ty can hold a value of any type inside one
// of a type of the standard library, where fmtHookOf does not look: a
// reflect.Value, a *log.Logger, a sql.Null (issue #826).
func stdHides(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) {
		return opensType(n, map[types.Type]bool{})
	}
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return stdHides(u.Elem(), seen)
	case *types.Slice:
		return stdHides(u.Elem(), seen)
	case *types.Array:
		return stdHides(u.Elem(), seen)
	case *types.Chan:
		return stdHides(u.Elem(), seen)
	case *types.Map:
		return stdHides(u.Key(), seen) || stdHides(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if stdHides(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// stdWrites tells what code can write of the errors of the standard library:
// an error of it (stdErrorWrites), and a variable of it that such an error can
// have (stdErrorWrites).
type stdWrites struct{ inside, vars bool }

// programWritesStd gives the stdWrites of the package and of those that it
// imports, directly or not.
func (t *translator) programWritesStd() stdWrites {
	if t.stdErrWrites == nil {
		w := t.stdErrorWrites()
		for _, q := range t.importsOf(t.pkg) {
			d := t.depModelOfPkg(q).stdErrWrite
			w.inside, w.vars = w.inside || d.inside, w.vars || d.vars
		}
		t.stdErrWrites = &w
	}
	return *t.stdErrWrites
}

// use adds the values of the variable that id names: only the last one before
// the use, if go2lean knows which one that is.
func (w *srcWalk) use(id *ast.Ident) bool {
	t := w.t
	o := t.info.ObjectOf(id)
	v, ok := o.(*types.Var)
	if !ok || v.IsField() || v.Pkg() == nil || v.Parent() == v.Pkg().Scope() {
		return w.object(o)
	}
	def, zero, private, ok := t.lastValue(id, v)
	if !ok {
		return w.object(o)
	}
	if zero {
		return true
	}
	shared := w.shared
	defer func() { w.shared = shared }()
	w.shared = shared || !private
	key := useKey{def.e, def.i, w.shared}
	if w.seenUse[key] {
		return true
	}
	w.seenUse[key] = true
	return w.value(def)
}

// object adds the values of a variable.
func (w *srcWalk) object(o types.Object) bool {
	t := w.t
	v, ok := o.(*types.Var)
	if !ok || v.IsField() || v.Pkg() == nil {
		return false
	}
	if v.Parent() == v.Pkg().Scope() {
		if v.Pkg() != t.pkg {
			return isError(v.Type()) && isStdPath(v.Pkg().Path()) && w.needs(srcErrors)
		}
		return t.constError(v)
	}
	// Any code between an assignment and the use can write the value.
	shared := w.shared
	defer func() { w.shared = shared }()
	w.shared = true
	if w.seenVar[v] {
		return true
	}
	w.seenVar[v] = true
	u := t.localUses()[v]
	if u == nil || !u.declared || u.other {
		return false
	}
	for _, s := range u.values {
		if !w.value(s) {
			return false
		}
	}
	return true
}

// value adds the values of an assignment: result i of the call s.e, or s.e.
func (w *srcWalk) value(s localValue) bool {
	if s.walk {
		return w.std(srcVars)
	}
	if s.i < 0 {
		return w.expr(s.e)
	}
	switch e := ast.Unparen(s.e).(type) {
	case *ast.CallExpr:
		return w.known(e, w.call(e, s.i))
	case *ast.UnaryExpr:
		return w.known(e, w.received(e.X)) // x, ok := <-ch
	}
	return false
}

// call adds the values of result i of the call c.
func (w *srcWalk) call(c *ast.CallExpr, i int) bool {
	t := w.t
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	fn = fn.Origin()
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || i >= sig.Results().Len() || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return false
	}
	path := fn.Pkg().Path()
	switch {
	case fn.Pkg() == t.pkg:
		return w.result(fn, i)
	case !isStdPath(path):
		clean := t.depModelOf(fn).clean[funcKey(fn)]
		if i >= len(clean) || clean[i].in(w.mode) == srcUnknown {
			return false
		}
		return w.std(clean[i].in(w.mode))
	case sig.Recv() != nil:
		return false
	}
	switch name := path + "." + fn.Name(); name {
	case "path/filepath.Walk", "path/filepath.WalkDir":
		lit := t.walkLit(c)
		return lit != nil && lit.Type.Results.List[0].Names == nil && w.returns(lit.Body, 1, 0)
	case "fmt.Errorf":
		// The text is made here, by the call, which the guard checks.
		return w.mode == srcPrint || w.args(c) && w.needs(srcErrors)
	case "errors.New":
		return true // it holds a string alone
	case "errors.Join":
		return w.args(c) && w.needs(srcErrors)
	default:
		if sharedStd[name] {
			return w.needs(srcErrors)
		}
		return cleanStd[name] && w.std(srcVars)
	}
}

// std adds what the errors of the standard library that a call gives need: n,
// or srcErrors if other code can have them.
func (w *srcWalk) std(n srcNeed) bool {
	if w.shared && n == srcVars {
		n = srcErrors
	}
	return w.needs(n)
}

// args adds the values of the arguments of c.
func (w *srcWalk) args(c *ast.CallExpr) bool {
	if c.Ellipsis.IsValid() {
		return false
	}
	for _, a := range c.Args {
		if !w.expr(a) {
			return false
		}
	}
	return true
}

// result adds the values of result i of fn, a function of the package.
func (w *srcWalk) result(fn *types.Func, i int) bool {
	t := w.t
	key := resKey{fn, i, w.mode, w.shared}
	if w.seenRes[key] {
		return true
	}
	w.seenRes[key] = true
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		return false
	}
	// A defer can write a named result after the return.
	if named := resultVar(t.info, fd.Type, i); named != nil && !w.object(named) {
		return false
	}
	return w.returns(fd.Body, fn.Type().(*types.Signature).Results().Len(), i)
}

// returns adds the values of result i of n in the return statements of body.
func (w *srcWalk) returns(body *ast.BlockStmt, n, i int) bool {
	ok := true
	eachReturn(body, func(r *ast.ReturnStmt) {
		switch {
		case !ok || len(r.Results) == 0:
		case len(r.Results) == 1 && n > 1:
			c, isCall := ast.Unparen(r.Results[0]).(*ast.CallExpr)
			ok = isCall && w.call(c, i)
		default:
			ok = w.expr(r.Results[i])
		}
	})
	return ok
}

// resultVar gives the variable of result i of a function type, or nil if it
// has no name.
func resultVar(info *types.Info, ft *ast.FuncType, i int) types.Object {
	if ft.Results == nil {
		return nil
	}
	for _, f := range ft.Results.List {
		if len(f.Names) == 0 {
			return nil
		}
		if i < len(f.Names) {
			return info.Defs[f.Names[i]] // nil for _
		}
		i -= len(f.Names)
	}
	return nil
}

// localValue is a value that the code gives to a local variable: the
// expression e, or result i of the call e if i >= 0, or, with walk, the error
// that filepath.Walk gives to its function literal.
type localValue struct {
	e    ast.Expr
	i    int
	walk bool
}

// localUse is how a local variable gets its values.
type localUse struct {
	values []localValue
	// declared: a var, a := or a named result of a function declaration, so
	// values has each value but the zero value. A parameter gets one from
	// each call.
	declared bool
	// other: it also gets values in another way (a range, its address).
	other bool
}

// localUses gives how each variable of a function gets its values, and each
// variable of the package that is not exported, so that no other package
// writes it.
func (t *translator) localUses() map[types.Object]*localUse {
	if t.localUse != nil {
		return t.localUse
	}
	t.localUse = map[types.Object]*localUse{}
	get := func(id *ast.Ident) *localUse {
		v, ok := t.info.ObjectOf(id).(*types.Var)
		if !ok || v.IsField() || v.Pkg() != t.pkg || v.Parent() == t.pkg.Scope() && v.Exported() {
			return &localUse{}
		}
		u := t.localUse[v]
		if u == nil {
			u = &localUse{}
			t.localUse[v] = u
		}
		return u
	}
	assign := func(l ast.Expr, v localValue) {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			u := get(id)
			u.values = append(u.values, v)
			u.declared = u.declared || t.info.Defs[id] != nil
		}
	}
	assignAll := func(lhs, rhs []ast.Expr) {
		for i, l := range lhs {
			if len(lhs) == len(rhs) {
				assign(l, localValue{e: rhs[i], i: -1})
			} else {
				assign(l, localValue{e: rhs[0], i: i})
			}
		}
	}
	other := func(e ast.Expr) {
		if id, ok := e.(*ast.Ident); ok {
			get(id).other = true
		}
	}
	visit := func(results []ast.Expr) func(ast.Node) bool {
		return func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				if n.Tok == token.ASSIGN || n.Tok == token.DEFINE {
					assignAll(n.Lhs, n.Rhs)
				}
			case *ast.ValueSpec:
				names := make([]ast.Expr, len(n.Names))
				for i, id := range n.Names {
					names[i] = id
					get(id).declared = true
				}
				if len(n.Values) > 0 {
					assignAll(names, n.Values)
				}
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if e != nil {
						other(ast.Unparen(e))
					}
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					other(ast.Unparen(n.X))
				}
			}
			return true
		}
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				ast.Inspect(d, visit(nil))
				continue
			}
			if fd.Body == nil {
				continue
			}
			// A return gives its values to the named results, which a defer can
			// read. Those of a function literal are not declared here.
			var results []ast.Expr
			if fd.Type.Results != nil {
				for _, r := range fd.Type.Results.List {
					for _, id := range r.Names {
						results = append(results, id)
						get(id).declared = true
					}
				}
			}
			ast.Inspect(fd.Body, visit(nil))
			if len(results) > 0 {
				eachReturn(fd.Body, func(r *ast.ReturnStmt) {
					if len(r.Results) > 0 {
						assignAll(results, r.Results)
					}
				})
			}
		}
	}
	return t.localUse
}

// eachReturn calls f for each return statement of a function body, not for
// those of the function literals in it.
func eachReturn(body *ast.BlockStmt, f func(*ast.ReturnStmt)) {
	ast.Inspect(body, func(n ast.Node) bool {
		if r, ok := n.(*ast.ReturnStmt); ok {
			f(r)
		}
		_, lit := n.(*ast.FuncLit)
		return !lit
	})
}

// ownFunc tells if each value of e, of a function type, is nil, a function
// literal, or a function or method of the package: the guard of this package
// checks its body. It follows a local variable, a variable of the package that
// is not exported, and a parameter of a function that is not exported and that
// the package only calls.
func (t *translator) ownFunc(e ast.Expr, seen map[types.Object]bool) bool {
	e = ast.Unparen(e)
	if isNil(t.info, e) {
		return true
	}
	switch e := e.(type) {
	case *ast.FuncLit:
		return true
	case *ast.CallExpr:
		return t.info.Types[e.Fun].IsType() && len(e.Args) == 1 && t.ownFunc(e.Args[0], seen)
	case *ast.SelectorExpr:
		if s := t.info.Selections[e]; s != nil && s.Kind() == types.MethodVal && !types.IsInterface(s.Recv()) {
			fn, ok := s.Obj().(*types.Func)
			return ok && t.declOf(fn) != nil
		}
	case *ast.Ident:
		switch o := t.info.Uses[e].(type) {
		case *types.Func:
			return t.declOf(o) != nil
		case *types.Var:
			if seen[o] {
				return true
			}
			seen[o] = true
			u := t.localUses()[o]
			if u == nil {
				u = &localUse{}
			}
			if u.other || !u.declared && !t.paramFuncs(o, seen) {
				return false
			}
			for _, v := range u.values {
				if v.i >= 0 || !t.ownFunc(v.e, seen) {
					return false
				}
			}
			return true
		}
	}
	return false
}

// paramFuncs tells if v is a parameter of a function declaration of the
// package that is not exported and has no receiver, each use of the function
// is a call, and ownFunc holds for v in each of them.
func (t *translator) paramFuncs(v *types.Var, seen map[types.Object]bool) bool {
	var fn *types.Func
	index := -1
	t.eachFunc(func(fd *ast.FuncDecl, f *types.Func) {
		sig := f.Type().(*types.Signature)
		for i := 0; i < sig.Params().Len(); i++ {
			if sig.Params().At(i) == v && sig.Recv() == nil && !f.Exported() && !(sig.Variadic() && i == sig.Params().Len()-1) {
				fn, index = f, i
			}
		}
	})
	if fn == nil {
		return false
	}
	calls := map[*ast.Ident]bool{}
	ok := true
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				if t.callee(n) != nil && t.callee(n).Origin() == fn {
					// f(g()) gives the parameter a result of g.
					ok = ok && len(n.Args) > index && len(n.Args) >= fn.Type().(*types.Signature).Params().Len()-1 && !t.isTuple(n.Args[0]) && t.ownFunc(n.Args[index], seen)
					calls[calleeIdent(n)] = true
				}
			case *ast.Ident:
				if o, isFunc := t.info.Uses[n].(*types.Func); isFunc && o.Origin() == fn {
					ok = ok && calls[n]
				}
			}
			return ok
		})
	}
	return ok
}

func (t *translator) isTuple(e ast.Expr) bool {
	_, ok := t.info.TypeOf(e).(*types.Tuple)
	return ok
}

// stdErrorWrites tells if the code of the package can put a value in an
// interface inside a value of the standard library that it did not make: pe.Err
// = x of a *fs.PathError. An error of the standard library can then hold any
// value, and sources knows nothing of it. That is an assignment to such a
// field or to the whole value, the address of the field, a conversion of a
// pointer to it to another type, or a type argument with it (func set[T
// any](p *T, x T)). It is also a write of a variable of the standard library that
// can hold such a value (io.EOF = x, a range into it, its address, or a part of
// it): a function of the standard library can give it, or put it in its error.
// Any use of package reflect, of an interface method and of unsafe that is not
// known to be harmless is a write too (stdwrite.go).
//
// Of these, a write of a variable alone (vars) can put a value in an error that
// no other code has: a new error of cleanStd can have io.EOF or another error
// variable inside, but the code that writes a field needs the error.
func (t *translator) stdErrorWrites() (w stdWrites) {
	found := false
	open := func(ty types.Type) bool {
		n, ok := types.Unalias(ty).(*types.Named)
		return ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) && !types.IsInterface(n) && types.Implements(types.NewPointer(n), errorIface()) && opensType(n, map[types.Type]bool{})
	}
	place := func(e ast.Expr) {
		if e == nil {
			return
		}
		if v := t.stdVarPart(e); v != nil {
			found = true
			w.vars = w.vars || cleanStdPackages[v.Pkg().Path()]
		}
		switch x := ast.Unparen(e).(type) {
		case *ast.StarExpr:
			found = found || open(t.info.TypeOf(x))
		case *ast.SelectorExpr:
			s := t.info.Selections[x]
			if s != nil && s.Kind() == types.FieldVal && s.Obj().Pkg() != nil && isStdPath(s.Obj().Pkg().Path()) && isError(s.Type()) {
				found = true
			}
		}
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					place(l)
				}
			case *ast.RangeStmt:
				place(n.Key)
				place(n.Value)
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					place(n.X)
				}
			case *ast.Ident:
				if found {
					break
				}
				o := t.info.Uses[n]
				if fn, ok := o.(*types.Func); ok {
					found = found || unwrapsMany(fn) || reflectWrite(fn) || reflectIface(fn)
				}
				if b, ok := o.(*types.Builtin); ok && b.Name() == "Slice" {
					found = true // unsafe.Slice(&pe.Op, 3) reaches the fields after Op
				}
				args := t.info.Instances[n].TypeArgs
				for i := 0; i < args.Len() && (o == nil || o.Pkg() == nil || !isStdPath(o.Pkg().Path())); i++ {
					typesIn(args.At(i), func(ty types.Type) { found = found || open(ty) })
				}
			case *ast.CallExpr:
				if !found && t.info.Types[n.Fun].IsType() && len(n.Args) == 1 {
					found = found || convertWrite(t.info.TypeOf(n.Args[0]), t.info.TypeOf(n), open)
				}
			}
			// The rest can also write a variable.
			return !(w.vars && found)
		})
	}
	w.inside = found
	return w
}

// cleanStdPackages is the packages of cleanStd, and those that they import that
// have an exported variable with an interface or a function in it. An error of
// cleanStd can depend on such a variable.
var cleanStdPackages = map[string]bool{
	"os": true, "io": true, "io/fs": true, "path": true, "path/filepath": true, "strconv": true, "time": true, "net": true, "net/url": true,
	"encoding/hex": true, "regexp": true, "regexp/syntax": true, "errors": true, "syscall": true, "context": true, "fmt": true, "bufio": true, "bytes": true,
}

// stdVarPart gives the variable if e is a variable of the standard library that
// can hold a value of any type, or a part of one, or else nil.
func (t *translator) stdVarPart(e ast.Expr) *types.Var {
	for {
		var id *ast.Ident
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			id = x // after a dot import
		case *ast.SelectorExpr:
			if t.info.Selections[x] != nil {
				e = x.X
				continue
			}
			id = x.Sel
		case *ast.IndexExpr:
			e = x.X
			continue
		case *ast.StarExpr:
			e = x.X
			continue
		default:
			return nil
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() && isStdPath(v.Pkg().Path()) && opensType(v.Type(), map[types.Type]bool{}) {
			return v
		}
		return nil
	}
}

// constError tells if v, a variable of the package of type error, has a value
// of errors.New that nothing changes.
func (t *translator) constError(v *types.Var) bool {
	return isError(v.Type()) && !t.varHoldsMemory(v) && t.varWrite(v) == ""
}

// cleanResult tells if a result of a function is nil or a value that has no
// effect in any program: if fmt prints it, and if other code gets it too.
// Each is srcUnknown if the value is not known to be one, or what it needs of
// the program.
type cleanResult struct{ print, give srcNeed }

func (c cleanResult) in(mode srcMode) srcNeed {
	if mode == srcGive {
		return c.give
	}
	return c.print
}

// cleanResults gives, by funcKey, the results of an interface type that are
// clean (cleanResult), for the functions of the package.
func (t *translator) cleanResults() (out map[string][]cleanResult) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	out = map[string][]cleanResult{}
	defer t.asDep()()
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		res := fn.Type().(*types.Signature).Results()
		clean := make([]cleanResult, res.Len())
		some := false
		for i := range clean {
			if ty := res.At(i).Type(); types.IsInterface(ty) && !isTypeParam(ty) {
				clean[i] = cleanResult{print: t.cleanFor(fn, i, srcPrint), give: t.cleanFor(fn, i, srcGive)}
				some = some || clean[i].print != srcUnknown
			}
		}
		if some {
			out[funcKey(fn)] = clean
		}
	})
	return out
}

// cleanFor tells if the values of result i of fn have no effect in any
// program: the importers of the package cannot put a value of a type of their
// own inside, and fmt runs no method of it that is not pure. It gives what they
// need of the program, or srcUnknown.
func (t *translator) cleanFor(fn *types.Func, i int, mode srcMode) srcNeed {
	w := t.newSrcWalk(mode)
	if !w.result(fn, i) {
		return srcUnknown
	}
	for _, ty := range w.out.types {
		if opensType(ty, map[types.Type]bool{}) {
			return srcUnknown
		}
		if h, _ := t.fmtHookOf(ty, map[types.Type]bool{}); h != "" {
			return srcUnknown
		}
		if name, _ := t.textPanic(ty); mode == srcGive && (name != "" || methodsOpen(ty)) {
			return srcUnknown
		}
	}
	return w.need
}

// checkGiven is crossReject for the argument a, of static type ty, of code of
// another package: for an argument of an interface type whose values are
// known, only their types count.
func (t *translator) checkGiven(a ast.Expr, ty types.Type, callee string, pkg *types.Package) {
	if t.isInterfaceExpr(a) {
		// The code can keep the value, and print it after a write of it.
		if tys, ok := t.sources(a, srcGive, true); ok {
			for _, ty := range tys {
				if t.crossReject(a, ty, callee, "an argument", pkg) {
					return
				}
			}
			return
		}
	}
	t.crossReject(a, ty, callee, "an argument", pkg)
}

// inertFunc tells if fn, a generic function of the package, does nothing with
// the values of its type parameters but move them: it makes no interface of
// one, and gives none to another function. So it does not print one, and no
// other code of its package gets one. The rule is on the types: the body has
// no value of a type that can hold an interface other than a type parameter,
// no other type with a type parameter as an argument, and no call, other than
// of a builtin, with an operand of a type that has a type parameter.
func (t *translator) inertFunc(fd *ast.FuncDecl, fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	if sig.Recv() != nil || sig.TypeParams().Len() == 0 || fd.Body == nil {
		return false
	}
	has := func(ty types.Type) bool { return ty != nil && hasTypeParam(ty, map[types.Type]bool{}) }
	inert := true
	results := func(sig *types.Signature) {
		inert = inert && !opensBesides(sig.Results(), map[types.Type]bool{})
	}
	results(sig)
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if o := t.info.ObjectOf(id); o != nil && o.Type() != nil {
				_, isVar := o.(*types.Var)
				inert = inert && !(isVar && opensBesides(o.Type(), map[types.Type]bool{}))
				if _, inst := t.info.Instances[id]; inst {
					inert = false
				}
			}
		}
		if lit, ok := n.(*ast.FuncLit); ok {
			if sig, ok := t.info.TypeOf(lit).(*types.Signature); ok {
				results(sig)
			}
		}
		if e, ok := n.(ast.Expr); ok {
			// The type of a function that is called is not a value: its operands
			// and its results are.
			if tv := t.info.Types[e]; tv.IsValue() {
				if _, isFunc := tv.Type.(*types.Signature); !isFunc {
					inert = inert && !opensBesides(tv.Type, map[types.Type]bool{})
				}
			}
		}
		if c, ok := n.(*ast.CallExpr); ok {
			tv := t.info.Types[c.Fun]
			b, isBuiltin := t.builtinName(c)
			switch {
			case isBuiltin:
				inert = inert && b != "panic" && b != "print" && b != "println"
			case tv.IsType() && !types.IsInterface(tv.Type):
			default:
				for _, a := range c.Args {
					inert = inert && !has(t.info.TypeOf(a))
				}
				if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
					inert = inert && !has(t.info.TypeOf(sel.X))
				}
			}
		}
		return inert
	})
	return inert
}

func (t *translator) builtinName(c *ast.CallExpr) (string, bool) {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return "", false
	}
	b, ok := t.info.Uses[id].(*types.Builtin)
	if !ok {
		return "", false
	}
	return b.Name(), true
}

// opensBesides is opensType without the type parameters: it tells if a value of
// type ty can hold an interface or a function, or has a type with a type
// parameter as its argument.
func opensBesides(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.TypeParam:
		return false
	case *types.Named:
		return u.TypeArgs().Len() > 0 || opensBesides(u.Underlying(), seen)
	case *types.Interface, *types.Signature:
		return true
	case *types.Pointer:
		return opensBesides(u.Elem(), seen)
	case *types.Slice:
		return opensBesides(u.Elem(), seen)
	case *types.Array:
		return opensBesides(u.Elem(), seen)
	case *types.Chan:
		return opensBesides(u.Elem(), seen)
	case *types.Map:
		return opensBesides(u.Key(), seen) || opensBesides(u.Elem(), seen)
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if opensBesides(u.At(i).Type(), seen) {
				return true
			}
		}
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if opensBesides(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// errorCallEffectOf is errorCallEffect for the call e.Error().
func (t *translator) errorCallEffectOf(e ast.Expr) string {
	tys, ok := t.sources(e, srcGive, false)
	for _, ty := range tys {
		h, _ := t.fmtHookOf(ty, map[types.Type]bool{})
		ok = ok && h == "" && t.errorPanic(ty) == ""
	}
	if ok {
		return ""
	}
	return t.errorCallEffect()
}
