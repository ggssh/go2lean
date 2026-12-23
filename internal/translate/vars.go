package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
	"strings"
)

// pkgVars checks the package-level variables. A variable that no function
// changes, with an initial value that has no call or a recognized pure
// initializer, is a constant in the model: a Lean definition. A variable
// with the value errors.New("…") is a sentinel error (see errors.go). A
// variable that only init functions write is a constant too: its value is
// the result of the init functions (see init.go). A variable that a
// function writes is a field of the state Mem (pkgstate.go, issue #134): its
// declaration goes to initSpecs, and its value after the init functions is
// the initial value of the field.
func (t *translator) pkgVars(decls []*ast.GenDecl, funcs []*ast.FuncDecl, inits []*ast.FuncDecl) []*ast.ValueSpec {
	t.initWritten = map[types.Object]bool{}
	for _, fd := range inits {
		for o := range t.writtenVars(fd.Body) {
			if v, ok := o.(*types.Var); ok && v.Parent() == t.pkg.Scope() {
				t.initWritten[o] = true
			}
		}
	}
	written := map[types.Object]bool{}
	for _, fd := range funcs {
		for o := range t.writtenVars(fd.Body) {
			written[o] = true
		}
	}
	// A function literal in the value of a package-level variable is a
	// function too.
	for _, d := range decls {
		for _, s := range d.Specs {
			for _, v := range s.(*ast.ValueSpec).Values {
				for o := range t.writtenVars(v) {
					written[o] = true
				}
			}
		}
	}
	var out []*ast.ValueSpec
	t.pkgVarNames = map[types.Object]string{}
	t.sentinels = map[types.Object]bool{}
	t.initSpecs = nil
	changing := map[types.Object]bool{}
	for o := range t.initWritten {
		changing[o] = true
	}
	for o := range t.stateVars {
		changing[o] = true
	}
	embedded := t.embedded()
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			if t.stateRejected[vs] {
				continue // findStateVars gave the error
			}
			if embedded[vs] {
				t.unsupported(vs, "a package-level variable with a //go:embed line (its value is a file)")
				continue
			}
			if anyOf(t, vs, changing) && anyStateOf(t, vs) {
				// A variable that a function changes (issue #134): a field
				// of Mem, with its value after the init functions.
				if len(vs.Values) > 0 && len(vs.Values) != len(vs.Names) {
					t.unsupportedIn(vs, "a package-level variable that a function changes, with a value of a call of more than one result", issuePkgState)
					continue
				}
				if bad := stateInitCall(t.info, vs.Values); bad != nil {
					t.unsupportedIn(bad, "a package-level variable that a function changes, with a call in its initial value other than make, len, cap, min, max or a conversion", issuePkgState)
					continue
				}
				if refersTo(t.info, vs.Values, changing) {
					t.unsupportedIn(vs, "a package-level variable whose value reads a variable that a function or an init function changes (Go gives it the value before)", issuePkgState)
					continue
				}
				t.initSpecs = append(t.initSpecs, vs)
				continue
			}
			if anyOf(t, vs, t.initWritten) {
				if anyOf(t, vs, written) {
					t.unsupportedIn(vs, "a package-level variable that an init function and another function write (it changes after the init functions run)", issuePkgState)
					continue
				}
				if len(vs.Values) > 0 && (len(vs.Values) != len(vs.Names) || anyHasCall(t.info, vs.Values)) {
					t.unsupportedIn(vs, "a package-level variable that an init function writes, with a call in its initial value", issueInit)
					continue
				}
				if refersTo(t.info, vs.Values, t.initWritten) {
					t.unsupportedIn(vs, "a package-level variable whose value reads a variable that an init function writes (Go gives it the value before init runs)", issueInit)
					continue
				}
				for _, n := range vs.Names {
					t.pkgVarNames[t.info.Defs[n]] = leanName(n.Name)
				}
				t.initSpecs = append(t.initSpecs, vs)
				continue
			}
			ok := len(vs.Values) == len(vs.Names) || (len(vs.Values) == 0 && (allMutexes(t, vs) || allPlainZero(t, vs)))
			for i, n := range vs.Names {
				obj := t.info.Defs[n]
				if !ok || written[obj] {
					ok = false
					break
				}
				if len(vs.Values) > 0 {
					value := vs.Values[i]
					_, reflectInit := t.reflectInitializer(obj, value)
					_, headerInit := httpHeaderKeyInit(t.info, n, value)
					if hasCall(t.info, value) && !isSentinelInit(t.info, value) && !isReplacerInit(t.info, value) && !reflectInit && !headerInit {
						ok = false
					}
				}
			}
			if !ok {
				t.unsupportedIn(vs, "package-level variables that a function changes, or with no value or a call in the value", issueLanguage)
				continue
			}
			if refersTo(t.info, vs.Values, t.initWritten) {
				t.unsupportedIn(vs, "a package-level variable whose value reads a variable that an init function writes (Go gives it the value before init runs)", issueInit)
				continue
			}
			if refersTo(t.info, vs.Values, changing) {
				t.unsupportedIn(vs, "a package-level variable whose value reads a variable that a function changes (Go gives it the value before)", issuePkgState)
				continue
			}
			for i, n := range vs.Names {
				t.pkgVarNames[t.info.Defs[n]] = leanName(n.Name)
				if len(vs.Values) > 0 && isSentinelInit(t.info, vs.Values[i]) {
					t.sentinels[t.info.Defs[n]] = true
				}
			}
			out = append(out, vs)
		}
	}
	t.sortByInitOrder(out)
	return out
}

// sortByInitOrder puts the variables in the order that Go initialises them
// (issue #344): a variable after the ones that its value uses, and the others
// in the order of the source. The model is a list of definitions, and Lean
// reads a name only after its definition.
func (t *translator) sortByInitOrder(specs []*ast.ValueSpec) {
	rank := map[types.Object]int{}
	for i, init := range t.info.InitOrder {
		for _, v := range init.Lhs {
			rank[v] = i
		}
	}
	key := func(vs *ast.ValueSpec) int {
		k := -1
		for _, n := range vs.Names {
			if r, ok := rank[t.info.Defs[n]]; ok && (k < 0 || r < k) {
				k = r
			}
		}
		return k
	}
	// A variable with no value keeps its place: only the others move.
	var slots []int
	var moved []*ast.ValueSpec
	for i, vs := range specs {
		if key(vs) >= 0 {
			slots = append(slots, i)
			moved = append(moved, vs)
		}
	}
	sort.SliceStable(moved, func(i, j int) bool { return key(moved[i]) < key(moved[j]) })
	for k, i := range slots {
		specs[i] = moved[k]
	}
}

// writtenVars gives the variables that are the root of a place that body
// writes: an assignment, ++ and --, &v, the key and value of a range, a
// call that writes an argument, and delete.
func (t *translator) writtenVars(body ast.Node) map[types.Object]bool {
	written := map[types.Object]bool{}
	root := func(e ast.Expr) types.Object {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return t.info.Uses[x]
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			case *ast.UnaryExpr:
				if x.Op != token.AND {
					return nil
				}
				e = x.X
			default:
				return nil
			}
		}
	}
	add := func(e ast.Expr) {
		if o := root(e); o != nil {
			written[o] = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				add(l)
			}
		case *ast.IncDecStmt:
			add(n.X)
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				add(n.X)
			}
		case *ast.RangeStmt:
			if n.Key != nil {
				add(n.Key)
			}
			if n.Value != nil {
				add(n.Value)
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				add(a)
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && id.Name == "delete" && len(n.Args) > 0 {
				add(n.Args[0])
			}
		}
		return true
	})
	return written
}

// pkgVarDecl translates a package-level variable that no function changes.
func (t *translator) pkgVarDecl(vs *ast.ValueSpec) string {
	f := &funcCtx{t: t, names: map[types.Object]string{}, usedNames: map[string]bool{}, mut: map[types.Object]bool{}, pure: true}
	var b strings.Builder
	for i, n := range vs.Names {
		obj := t.info.Defs[n]
		if n.IsExported() && holdsReflect(obj.Type(), map[types.Type]bool{}) {
			t.unsupported(n, "the exported variable "+n.Name+" of type "+types.TypeString(obj.Type(), t.qualifier)+" (another package can set it to a Type or Value outside the represented metadata)")
		}
		if len(vs.Values) == 0 {
			// var mu sync.Mutex: the zero value, with no state (see sys.go).
			zero := "{}"
			if !allMutexes(t, vs) {
				// var Nil UUID: the zero value of a type that holds no slice,
				// map or pointer (allPlainZero), which no function changes.
				zero = strip(t.zero(obj.Type(), n))
			}
			fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\ndef %s : %s := %s\n", n.Name, leanName(n.Name), t.leanType(obj.Type(), n), zero)
			if a, ok := obj.Type().Underlying().(*types.Array); ok && zero != "{}" {
				fmt.Fprintf(&b, "\n@[go_simp] theorem %s.size_eq : %s.data.size = %d := rfl\n", leanName(n.Name), leanName(n.Name), a.Len())
			}
			continue
		}
		value := vs.Values[i]
		if t.sentinels[obj] {
			// A sentinel: its identity is its import path and name.
			msg := ast.Unparen(value).(*ast.CallExpr).Args[0]
			fmt.Fprintf(&b, "/-- `var %s = errors.New(…)` (no function changes it): a sentinel error. -/\n", n.Name)
			fmt.Fprintf(&b, "@[go_simp] def %s : Option Go2Lean.Err :=\n  errorsSentinel %q %s\n", leanName(n.Name), t.sentinelID(obj), atom(f.value(msg)))
			continue
		}
		if isReplacerInit(t.info, value) {
			// strings.NewReplacer with an even number of arguments: it does
			// not panic, so its value is a definition.
			var args []string
			for _, a := range ast.Unparen(value).(*ast.CallExpr).Args {
				args = append(args, f.valueAs(a, types.Typ[types.String]))
			}
			fmt.Fprintf(&b, "/-- `var %s = strings.NewReplacer(…)` (no function changes it) -/\n", n.Name)
			fmt.Fprintf(&b, "@[go_simp] def %s : %s :=\n  some (Strings.replacerOf [%s])\n", leanName(n.Name), t.leanType(obj.Type(), n), strings.Join(args, ", "))
			continue
		}
		if descriptor, ok := t.reflectInitializer(obj, value); ok {
			fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\ndef %s : %s :=\n  %s\n", n.Name, leanName(n.Name), t.leanType(obj.Type(), n), descriptor)
			continue
		}
		if key, ok := httpHeaderKeyInit(t.info, n, value); ok {
			fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\ndef %s : GoString :=\n  HttpHeader.canonicalKey %s\n", n.Name, leanName(n.Name), atom(stringLit(key)))
			continue
		}
		if a, ok := obj.Type().Underlying().(*types.Array); ok && a.Len() > 32 {
			// The proof of the length of a long literal is deep.
			b.WriteString("set_option maxRecDepth 20000 in\n")
		}
		fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\n", n.Name)
		fmt.Fprintf(&b, "def %s : %s :=\n  %s\n", leanName(n.Name), t.leanType(obj.Type(), n), strip(f.valueAs(value, obj.Type())))
		if a, ok := obj.Type().Underlying().(*types.Array); ok {
			// The proofs use the size of a table, for example for an index.
			if a.Len() > 32 {
				b.WriteString("\nset_option maxRecDepth 20000 in")
			}
			fmt.Fprintf(&b, "\n@[go_simp] theorem %s.size_eq : %s.data.size = %d := rfl\n", leanName(n.Name), leanName(n.Name), a.Len())
		}
	}
	return b.String()
}

// httpHeaderKeyInit recognizes a closed string initializer whose evaluation
// cannot panic or observe package state.
func httpHeaderKeyInit(info *types.Info, name *ast.Ident, e ast.Expr) (string, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || name.IsExported() || len(c.Args) != 1 || !isPkgFunc(info, c, "net/http", "CanonicalHeaderKey") {
		return "", false
	}
	value := info.Types[c.Args[0]].Value
	if value == nil || value.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value), true
}

// isReplacerInit tells if e is strings.NewReplacer with an even number of
// arguments, none of them with a call and no args...: the value of a
// package-level variable, which cannot panic.
func isReplacerInit(info *types.Info, e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !isPkgFunc(info, c, "strings", "NewReplacer") || c.Ellipsis.IsValid() || len(c.Args)%2 != 0 {
		return false
	}
	for _, a := range c.Args {
		if hasCall(info, a) {
			return false
		}
	}
	return true
}

// refersTo tells if an expression of es names a variable of vars.
func refersTo(info *types.Info, es []ast.Expr, vars map[types.Object]bool) bool {
	found := false
	for _, e := range es {
		ast.Inspect(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && vars[info.Uses[id]] {
				found = true
			}
			return !found
		})
	}
	return found
}

// anyStateOf tells if a variable of a declaration changes (pkgstate.go).
func anyStateOf(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		if t.isStateObj(t.info.Defs[n]) {
			return true
		}
	}
	return false
}

// stateInitCall gives a call in the initial value of a variable that
// changes, other than make, len, cap, min, max and conversions, or nil. Its
// value is a field of Mem, made before any function of the package.
func stateInitCall(info *types.Info, es []ast.Expr) ast.Node {
	var bad ast.Node
	for _, e := range es {
		ast.Inspect(e, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || bad != nil {
				return bad == nil
			}
			if info.Types[c.Fun].IsType() {
				return true
			}
			if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
				if b, ok := info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "make", "len", "cap", "min", "max":
						return true
					}
				}
			}
			bad = c
			return false
		})
	}
	return bad
}

// anyOf tells if a variable of a declaration is in vars.
func anyOf(t *translator, vs *ast.ValueSpec, vars map[types.Object]bool) bool {
	for _, n := range vs.Names {
		if vars[t.info.Defs[n]] {
			return true
		}
	}
	return false
}

// anyHasCall tells if an expression of es has a call.
func anyHasCall(info *types.Info, es []ast.Expr) bool {
	for _, e := range es {
		if hasCall(info, e) {
			return true
		}
	}
	return false
}

// allMutexes tells if each variable of a declaration with no value is a
// sync.Mutex or a sync.RWMutex: the zero value is the model of it.
func allMutexes(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		l, ok := sysType(t.info.Defs[n].Type())
		if !ok || (l != "Go2Lean.Mutex" && l != "Go2Lean.RWMutex") {
			return false
		}
	}
	return true
}

// allPlainZero tells if each variable of a declaration with no value has a type
// of plain data: numbers, booleans, strings, and arrays and structs of them,
// with no slice, map, pointer, interface, function, channel or type of
// another package (a sync.Mutex, say). Its zero value is a plain value, as in
// Go, and no function writes the variable (pkgVars checks), so no other name
// can see it (issue #439: google/uuid has var Nil UUID).
func allPlainZero(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		if !plainData(t, t.info.Defs[n].Type(), 8) {
			return false
		}
	}
	return true
}

func plainData(t *translator, ty types.Type, depth int) bool {
	if depth == 0 {
		return false
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && (n.Obj().Pkg() != t.pkg || n.TypeArgs().Len() > 0) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsUntyped == 0 && u.Kind() != types.UnsafePointer
	case *types.Array:
		return plainData(t, u.Elem(), depth-1)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !plainData(t, u.Field(i).Type(), depth-1) {
				return false
			}
		}
		return true
	}
	return false
}
