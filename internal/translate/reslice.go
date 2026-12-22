package translate

import (
	"go/ast"
	"go/types"
)

// checkReslice rejects, in a function with //lean:may_panic, a slice
// expression on a slice whose upper bound is not the length (issue #400).
//
// Go allows s[:n] with len(s) < n <= cap(s) and the model has no capacity,
// so the model panics where Go returns a slice. A panic is permitted by
// //lean:may_panic, and then the postcondition is proved for the returns
// only: a contract could prove "result == 99" about a function that returns
// 3. Without //lean:may_panic the proof must show that the model does not
// panic, and then Go does not panic either, so the contract is sound.
func (f *funcCtx) checkReslice() {
	if !docHas(f.fd.Doc, "//lean:may_panic") || f.fd.Body == nil {
		return
	}
	t := f.t
	for _, se := range t.badReslices(f.fd.Body) {
		t.unsupportedFix(se, "a slice expression with an upper bound that can be more than the length, in a function with //lean:may_panic",
			"Go allows an upper bound up to cap(s) and the model has no capacity, so the model panics where Go returns, and //lean:may_panic would let a contract prove a false postcondition (issue #400)",
			"Move the slice expression into a function without //lean:may_panic, with a //lean:requires line that bounds it by len(s), or use len(s) as the upper bound")
	}
	// A call of a function that reaches such an expression is the same
	// (issue #407): the callee can have //lean:requires that bound it, and
	// the call in the model still panics where Go returns.
	t.capTainted()
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, u := range t.capUsesIn(n) {
			if t.capReaches(u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" in a function with //lean:may_panic, which reaches a slice expression with an upper bound that can be more than the length",
					u.Name()+" (or a function that it uses) slices a slice up to a bound that Go allows up to cap(s); the model has no capacity, so the call panics in the model where Go returns, and //lean:may_panic would let a contract prove a false postcondition (issue #407)",
					"Do not use it in a function with //lean:may_panic, or change it to use len(s) as the upper bound")
				break
			}
		}
		return true
	})
}

// badReslices gives the slice expressions in n on a slice whose upper bound
// is not len of the slice, 0 or absent.
func (t *translator) badReslices(n ast.Node) []*ast.SliceExpr {
	var out []*ast.SliceExpr
	ast.Inspect(n, func(n ast.Node) bool {
		se, ok := n.(*ast.SliceExpr)
		if !ok {
			return true
		}
		if _, ok := t.typeOf(se.X).Underlying().(*types.Slice); !ok {
			return true // a string or an array: the capacity is the length
		}
		bound := se.High
		if se.Slice3 {
			bound = se.Max
		}
		if bound == nil || t.isLenOf(bound, se.X) || t.isZeroConst(bound) {
			return true
		}
		out = append(out, se)
		return true
	})
	return out
}

// capTainted computes, once, the functions of the package that reach a slice
// expression that badReslices finds (see taintFrom).
func (t *translator) capTainted() {
	if t.capTaint != nil {
		return
	}
	t.capTaint = t.taintFrom(func(n ast.Node) bool { return len(t.badReslices(n)) > 0 }, t.capDepTainted)
}

// declGraph computes, once, the declarations of the package (functions,
// methods and package-level variables) with a body that the model
// translates, and which of them use which: a use of a method of an
// interface reaches each method of that name; a use of a type reaches its
// methods that a standard library function calls. A //lean:trusted function
// has no translated body.
func (t *translator) declGraph() {
	if t.declNodes != nil {
		return
	}
	nodes := map[types.Object]ast.Node{}
	byName := map[string][]types.Object{} // method name -> methods of the package
	typeMethods := map[types.Object][]types.Object{}
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				obj := t.info.Defs[d.Name]
				if obj == nil || d.Body == nil || docHas(d.Doc, "//lean:trusted") || t.defDirective(d) != nil {
					continue
				}
				nodes[obj] = d
				if d.Recv != nil {
					byName[d.Name.Name] = append(byName[d.Name.Name], obj)
					if sig, ok := obj.Type().(*types.Signature); ok && sig.Recv() != nil {
						rt := sig.Recv().Type()
						if p, ok := rt.(*types.Pointer); ok {
							rt = p.Elem()
						}
						if n, ok := types.Unalias(rt).(*types.Named); ok {
							typeMethods[n.Obj()] = append(typeMethods[n.Obj()], obj)
						}
					}
				}
			case *ast.GenDecl:
				for _, sp := range d.Specs {
					if vs, ok := sp.(*ast.ValueSpec); ok {
						for _, n := range vs.Names {
							if obj := t.info.Defs[n]; obj != nil {
								nodes[obj] = vs
							}
						}
					}
				}
			}
		}
	}
	t.capByName, t.capTypeMethods = byName, typeMethods
	users := map[types.Object][]types.Object{}   // used -> the declarations that use it
	depUses := map[types.Object][]types.Object{} // declaration -> the functions of other packages that it uses
	for obj, node := range nodes {
		body := node
		if fd, ok := node.(*ast.FuncDecl); ok {
			body = fd.Body // not the receiver, which names the type of its own methods
		}
		ast.Inspect(body, func(n ast.Node) bool {
			for _, u := range t.capUsesIn(n) {
				if _, ok := nodes[u]; ok {
					users[u] = append(users[u], obj)
				}
				if u.Pkg() != nil && u.Pkg() != t.pkg {
					depUses[obj] = append(depUses[obj], u)
				}
			}
			return true
		})
	}
	t.declNodes, t.declUsers, t.declDepUses = nodes, users, depUses
}

// taintFrom gives the declarations of the package (see declGraph) that
// reach a node where seed holds: those that contain one, those that use a
// function of another package of the program where dep holds, and each
// declaration that uses a tainted one.
func (t *translator) taintFrom(seed func(ast.Node) bool, dep func(types.Object) bool) map[types.Object]bool {
	t.declGraph()
	taint := map[types.Object]bool{}
	var queue []types.Object
	for obj, node := range t.declNodes {
		tainted := seed(node)
		for _, u := range t.declDepUses[obj] {
			if tainted {
				break
			}
			tainted = dep(u)
		}
		if tainted {
			taint[obj] = true
			queue = append(queue, obj)
		}
	}
	for len(queue) > 0 {
		o := queue[0]
		queue = queue[1:]
		for _, u := range t.declUsers[o] {
			if !taint[u] {
				taint[u] = true
				queue = append(queue, u)
			}
		}
	}
	return taint
}

// depErrorMethods gives the Error methods of the types of the other packages
// of the program that the package imports, also through another package.
func (t *translator) depErrorMethods() []types.Object {
	var out []types.Object
	seen := map[*types.Package]bool{}
	var walk func(p *types.Package)
	walk = func(p *types.Package) {
		for _, im := range p.Imports() {
			if seen[im] || !t.isDep(im) {
				continue
			}
			seen[im] = true
			walk(im)
			for _, name := range im.Scope().Names() {
				tn, ok := im.Scope().Lookup(name).(*types.TypeName)
				if !ok || tn.IsAlias() {
					continue
				}
				named, ok := tn.Type().(*types.Named)
				if !ok {
					continue
				}
				for i := range named.NumMethods() {
					if m := named.Method(i); m.Name() == "Error" {
						out = append(out, m)
					}
				}
			}
		}
	}
	walk(t.pkg)
	return out
}

// stdCalled are the methods that a function of the standard library can call
// on a value that it is given.
var stdCalled = map[string]bool{"Less": true, "Swap": true, "Len": true, "Error": true, "String": true,
	"Unwrap": true, "Is": true, "As": true, "Read": true, "Write": true, "ReadByte": true,
	"WriteByte": true, "WriteString": true, "Format": true}

// capUses gives the declarations of the package that the identifier id uses:
// a function, a method (each method of that name for an interface), or a
// variable; or a function of another package of the program. A use of the
// Error method of the type error is a use of each Error method of the program.
func (t *translator) capUses(id *ast.Ident) []types.Object {
	switch u := t.info.Uses[id].(type) {
	case *types.Func:
		u = u.Origin()
		if u.Pkg() != t.pkg {
			if t.isDep(u.Pkg()) {
				return []types.Object{u}
			}
			if u.Pkg() == nil && u.Name() == "Error" {
				return append(t.depErrorMethods(), t.capByName["Error"]...)
			}
			return nil
		}
		if sig, ok := u.Type().(*types.Signature); ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
			return t.capByName[u.Name()]
		}
		return []types.Object{u}
	case *types.Var:
		if u.Pkg() == t.pkg {
			return []types.Object{u.Origin()}
		}
	}
	return nil
}

// capUsesIn is capUses for a node of a body: an identifier, or a call of a
// function of the standard library, which can call the methods that the
// standard library calls (stdCalled) on its arguments: sort.Sort(byLen(x))
// calls Less, fmt.Sprintf("%v", x) calls String, and json.Marshal(x) calls
// MarshalText.
func (t *translator) capUsesIn(n ast.Node) []types.Object {
	switch n := n.(type) {
	case *ast.Ident:
		return t.capUses(n)
	case *ast.CallExpr:
		fn := t.callee(n)
		if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
			return nil
		}
		var out []types.Object
		if m := t.json.marshalText[n]; m != nil {
			out = append(out, m.Origin())
		}
		for _, a := range n.Args {
			ty := types.Unalias(t.typeOf(a))
			if p, ok := ty.(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if nm, ok := ty.(*types.Named); ok {
				for _, m := range t.capTypeMethods[nm.Obj()] {
					if stdCalled[m.Name()] {
						out = append(out, m)
					}
				}
			}
		}
		return out
	}
	return nil
}

// capReaches tells whether the declaration u is tainted.
func (t *translator) capReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.capDepTainted(u)
	}
	return t.capTaint[u]
}

// capDepTainted tells whether u, a function of another package of the
// program, reaches a slice expression that badReslices finds.
func (t *translator) capDepTainted(u types.Object) bool {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return false
	}
	m := t.depModelOf(f)
	return m.err == nil && m.capTaint[funcKey(f)]
}

// capTaintNames gives the functions of the package that reach a slice
// expression, by funcKey, for the packages that use it (see depModel).
func (t *translator) capTaintNames() map[string]bool {
	t.capTainted()
	out := map[string]bool{}
	for obj := range t.capTaint {
		if f, ok := obj.(*types.Func); ok {
			out[funcKey(f)] = true
		}
	}
	return out
}

// isLenOf tells whether e is len(x), with no call inside x.
func (t *translator) isLenOf(e, x ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || hasCall(t.info, x) {
		return false
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if _, ok := t.info.Uses[id].(*types.Builtin); !ok || id.Name != "len" {
		return false
	}
	return types.ExprString(ast.Unparen(c.Args[0])) == types.ExprString(ast.Unparen(x))
}

// isZeroConst tells whether e is the constant 0.
func (t *translator) isZeroConst(e ast.Expr) bool {
	tv, ok := t.info.Types[e]
	return ok && tv.Value != nil && tv.Value.String() == "0"
}
