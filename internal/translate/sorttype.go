package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// sort.Sort and sort.Stable take a sort.Interface, an interface of another
// package. go2lean supports the common form of it, a named slice type of the
// package with the three methods in the standard form:
//
//	type ByAge []Person
//	func (a ByAge) Len() int           { return len(a) }
//	func (a ByAge) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }
//	func (a ByAge) Less(i, j int) bool { return a[i].Age < a[j].Age }
//
// and the call sort.Sort(ByAge(people)) (or sort.Stable or sort.IsSorted)
// with a slice variable, sort.IntSlice(x) and sort.StringSlice(x) (with <),
// and sort.Reverse of these (with the arguments of less swapped). The type and its three methods are not translated. The call is
// the model of sort.Slice, with the Less method as the less function: Len
// and Swap have the standard form, so the sort is a sort of the elements, and
// Less must read the slice only as a[i] and a[j] (see lessLit). Another use
// of the type is an error.

// sortType is a named slice type that sort.Sort and sort.Stable can use.
type sortType struct {
	named *types.Named
	less  *ast.FuncDecl
}

// findSortTypes finds the named slice types of the package that have Len and
// Swap in the standard form and a Less method.
func (t *translator) findSortTypes() {
	t.sortTypes = map[*types.TypeName]*sortType{}
	decls := map[*types.Func]*ast.FuncDecl{}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Recv != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					decls[fn] = fd
				}
			}
		}
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.TYPE {
				continue
			}
			for _, s := range gd.Specs {
				ts := s.(*ast.TypeSpec)
				at, ok := ts.Type.(*ast.ArrayType)
				if !ok || at.Len != nil || ts.Assign.IsValid() || ts.TypeParams != nil {
					continue
				}
				obj, ok := t.info.Defs[ts.Name].(*types.TypeName)
				if !ok {
					continue
				}
				named, ok := obj.Type().(*types.Named)
				if !ok {
					continue
				}
				m := map[string]*ast.FuncDecl{}
				for i := 0; i < named.NumMethods(); i++ {
					fn := named.Method(i)
					if sig := fn.Type().(*types.Signature); sig.Recv() != nil && types.Identical(sig.Recv().Type(), named) {
						m[fn.Name()] = decls[fn]
					}
				}
				if m["Len"] == nil || m["Less"] == nil || m["Swap"] == nil {
					continue
				}
				if t.standardLen(m["Len"]) && t.standardSwap(m["Swap"]) {
					t.sortTypes[obj] = &sortType{named: named, less: m["Less"]}
				}
			}
		}
	}
}

// recvObj gives the variable of the receiver of a method, or nil if it has no
// name.
func (t *translator) recvObj(fd *ast.FuncDecl) types.Object {
	if fd.Recv == nil || len(fd.Recv.List) != 1 || len(fd.Recv.List[0].Names) != 1 {
		return nil
	}
	return t.info.Defs[fd.Recv.List[0].Names[0]]
}

// standardLen tells if the method is `return len(a)`.
func (t *translator) standardLen(fd *ast.FuncDecl) bool {
	r := t.recvObj(fd)
	if r == nil || fd.Body == nil || len(fd.Body.List) != 1 {
		return false
	}
	ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	c, ok := ast.Unparen(ret.Results[0]).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return false
	}
	fun, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if b, ok := t.info.Uses[fun].(*types.Builtin); !ok || b.Name() != "len" {
		return false
	}
	x, ok := ast.Unparen(c.Args[0]).(*ast.Ident)
	return ok && t.info.Uses[x] == r
}

// standardSwap tells if the method is `a[i], a[j] = a[j], a[i]`.
func (t *translator) standardSwap(fd *ast.FuncDecl) bool {
	r := t.recvObj(fd)
	if r == nil || fd.Body == nil || len(fd.Body.List) != 1 {
		return false
	}
	var params []types.Object
	for _, fld := range fd.Type.Params.List {
		for _, n := range fld.Names {
			params = append(params, t.info.Defs[n])
		}
	}
	if len(params) != 2 || params[0] == nil || params[1] == nil {
		return false
	}
	as, ok := fd.Body.List[0].(*ast.AssignStmt)
	if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 2 || len(as.Rhs) != 2 {
		return false
	}
	// elem gives the index variable of an expression a[k].
	elem := func(e ast.Expr) types.Object {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		if !ok {
			return nil
		}
		x, ok := ast.Unparen(ix.X).(*ast.Ident)
		if !ok || t.info.Uses[x] != r {
			return nil
		}
		k, ok := ast.Unparen(ix.Index).(*ast.Ident)
		if !ok {
			return nil
		}
		return t.info.Uses[k]
	}
	l0, l1, r0, r1 := elem(as.Lhs[0]), elem(as.Lhs[1]), elem(as.Rhs[0]), elem(as.Rhs[1])
	if l0 == nil || l1 == nil || l0 == l1 || l0 != r1 || l1 != r0 {
		return false
	}
	isParam := func(o types.Object) bool { return o == params[0] || o == params[1] }
	return isParam(l0) && isParam(l1)
}

// sortTypeOf gives the sort type that a method belongs to, or nil.
func (t *translator) sortTypeOf(fn *types.Func) *sortType {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return nil
	}
	named, ok := sig.Recv().Type().(*types.Named)
	if !ok {
		return nil
	}
	return t.sortTypes[named.Obj()]
}

// isSortMethod tells if the declaration is Len, Less or Swap of a sort type.
func (t *translator) isSortMethod(fd *ast.FuncDecl) bool {
	if fd.Recv == nil || len(t.sortTypes) == 0 {
		return false
	}
	fn, ok := t.info.Defs[fd.Name].(*types.Func)
	return ok && t.isSortMethodFunc(fn)
}

// isSortMethodFunc tells if fn is Len, Less or Swap of a sort type.
func (t *translator) isSortMethodFunc(fn *types.Func) bool {
	switch fn.Name() {
	case "Len", "Less", "Swap":
		return t.sortTypeOf(fn) != nil
	}
	return false
}

// recvName gives the name of the receiver type of a method.
func recvName(fn *types.Func) string {
	if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
		if n, ok := sig.Recv().Type().(*types.Named); ok {
			return n.Obj().Name()
		}
	}
	return fn.Name()
}

// sortSrc is an argument of sort.Sort that go2lean supports: T(x) for a
// sort type T of the package, sort.IntSlice(x) or sort.StringSlice(x), or
// sort.Reverse of one of these.
type sortSrc struct {
	x       ast.Expr
	slice   types.Type // the underlying type of T, which x must have
	st      *sortType  // T, or nil for sort.IntSlice and sort.StringSlice
	name    string     // the name of T, for messages
	reverse bool
}

// isSortReverse tells if e is the function sort.Reverse.
func (t *translator) isSortReverse(e ast.Expr) bool {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := t.info.Uses[sel.Sel].(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg() != t.pkg && fn.Pkg().Path() == "sort" &&
		fn.Name() == "Reverse" && fn.Type().(*types.Signature).Recv() == nil
}

// sortArg gives the argument of sort.Sort, or nil.
func (t *translator) sortArg(e ast.Expr) *sortSrc {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return nil
	}
	if t.isSortReverse(c.Fun) {
		if s := t.sortArg(c.Args[0]); s != nil {
			r := *s
			r.reverse = !r.reverse
			return &r
		}
		return nil
	}
	tv, ok := t.info.Types[c.Fun]
	if !ok || !tv.IsType() {
		return nil
	}
	named, ok := tv.Type.(*types.Named)
	if !ok {
		return nil
	}
	if st := t.sortTypes[named.Obj()]; st != nil {
		return &sortSrc{x: c.Args[0], slice: named.Underlying(), st: st, name: named.Obj().Name()}
	}
	if o := named.Obj(); o.Pkg() != nil && o.Pkg().Path() == "sort" && (o.Name() == "IntSlice" || o.Name() == "StringSlice") {
		return &sortSrc{x: c.Args[0], slice: named.Underlying(), name: "sort." + o.Name()}
	}
	return nil
}

// inoutArg gives the variable that a call writes through the argument e: for
// sort.Sort(T(x)), it is x.
func (t *translator) inoutArg(e ast.Expr) ast.Expr {
	if s := t.sortArg(e); s != nil {
		return s.x
	}
	return e
}

// inspectSortCallbacks visits the Go nodes and the Less bodies that lowering
// inlines. Each body contributes its dependencies at most once per walk.
func (t *translator) inspectSortCallbacks(root ast.Node, visit func(ast.Node) bool) {
	seen := map[*sortType]bool{}
	var inspect func(ast.Node) bool
	inspect = func(n ast.Node) bool {
		if !visit(n) {
			return false
		}
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) != 1 {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil {
			return true
		}
		m, ok := t.stdModel(fn)
		if !ok || !m.sortIface {
			return true
		}
		if src := t.sortArg(c.Args[0]); src != nil && src.st != nil && !seen[src.st] {
			seen[src.st] = true
			ast.Inspect(src.st.less.Body, inspect)
		}
		return true
	}
	ast.Inspect(root, inspect)
}

// sortIfaceCall translates sort.Sort(T(x)) and sort.Stable(T(x)), where s is
// the Lean model.
func (f *funcCtx) sortIfaceCall(s string, c *ast.CallExpr) string {
	t := f.t
	name := "sort.Sort"
	if fn := t.calledFunc(c); fn != nil {
		name = "sort." + fn.Name()
	}
	if len(c.Args) != 1 {
		return t.unsupported(c, "this call of "+name)
	}
	src := t.sortArg(c.Args[0])
	if src == nil {
		return t.unsupported(c, name+" of a value that is not T(x): go2lean supports a conversion T(x) of a slice variable x to sort.IntSlice, sort.StringSlice or a named slice type T of the package with the methods Len, Less and Swap in the standard form (Len: return len(a); Swap: a[i], a[j] = a[j], a[i]), and sort.Reverse of such a conversion")
	}
	if e := t.sortSrcSlice(name, src); e != "" {
		return e
	}
	if src.st != nil {
		if t.sortLessActive[src.st] {
			return t.unsupported(c, "recursive expansion of the Less method of "+src.name+" through "+name)
		}
		if t.sortLessActive == nil {
			t.sortLessActive = map[*sortType]bool{}
		}
		t.sortLessActive[src.st] = true
		defer delete(t.sortLessActive, src.st)
	}
	lt := f.sortLess(src)
	return s + " " + atom(f.value(src.x.(*ast.Ident))) + " " + atom(lt)
}

// sortSrcSlice checks the slice of the argument of sort.Sort or sort.IsSorted:
// it is a variable of the underlying type of T. It gives "" or an error.
func (t *translator) sortSrcSlice(name string, src *sortSrc) string {
	x := src.x
	id, ok := ast.Unparen(x).(*ast.Ident)
	if !ok {
		return t.unsupported(x, name+" of a slice that is not a variable")
	}
	if v, ok := t.info.Uses[id].(*types.Var); !ok || v.IsField() {
		return t.unsupported(x, name+" of a slice that is not a variable")
	}
	if !types.Identical(t.info.Types[x].Type, src.slice) {
		return t.unsupported(x, name+" of a slice whose type is not the underlying type of "+src.name)
	}
	src.x = id
	return ""
}

// sortLess gives the less function of the argument of sort.Sort.
func (f *funcCtx) sortLess(src *sortSrc) string {
	t := f.t
	var lt string
	if src.st == nil {
		lt = "Std.cmpLess"
	} else {
		fd := src.st.less
		recv := t.recvObj(fd)
		rname := "_"
		if recv == nil {
			// The method does not read the slice.
			recv = types.NewVar(token.NoPos, t.pkg, "_", src.st.named)
		} else {
			rname = recv.Name()
		}
		sig := t.info.Defs[fd.Name].Type().(*types.Signature)
		lit := &ast.FuncLit{Type: fd.Type, Body: fd.Body}
		t.info.Types[lit] = types.TypeAndValue{Type: sig}
		lt = f.lessFunc(recv, rname, "the Less method of "+src.name, lit)
	}
	if src.reverse {
		lt = "Std.revLess " + atom(lt)
	}
	return lt
}
