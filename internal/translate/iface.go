package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// An interface of the package is a closed sum type in the model: one case
// for each struct type of the package that implements it (with value
// receivers), and nil. A method call on an interface value is a dispatcher
// that matches on the case. A value of another package cannot be in it.

// interfaceDecl translates `type I interface { … }`.
func (t *translator) interfaceDecl(s *ast.TypeSpec) string {
	obj := t.info.Defs[s.Name].(*types.TypeName)
	impls := t.implsOf(obj)
	if t.impls == nil {
		t.impls = map[*types.TypeName][]*types.TypeName{}
	}
	t.impls[obj] = impls
	name := leanName(s.Name.Name)
	var b strings.Builder
	fmt.Fprintf(&b, "/-- `type %s interface`: the struct types of the package that implement it, or nil. -/\n", s.Name.Name)
	fmt.Fprintf(&b, "inductive %s where\n  | nil\n", name)
	for _, im := range impls {
		fmt.Fprintf(&b, "  | %s (v : %s)\n", leanName(im.Name()), leanName(im.Name()))
	}
	b.WriteString("  deriving Inhabited\n")
	fmt.Fprintf(&b, "\n@[simp, go_simp] def %s.isNil : %s → Bool\n  | .nil => true\n", name, name)
	if len(impls) > 0 {
		// With no implementation `| _` is redundant (issue #339).
		b.WriteString("  | _ => false\n")
	}
	return b.String()
}

// ifaceOf gives the interface type name of the package for a type, or nil.
func (t *translator) ifaceOf(ty types.Type) *types.TypeName {
	named, ok := ty.(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg {
		return nil
	}
	if _, ok := named.Underlying().(*types.Interface); !ok {
		return nil
	}
	return named.Obj()
}

// ifaceCall gives the interface and the method of a call x.M() where x has
// an interface type of the package.
func (t *translator) ifaceCall(c *ast.CallExpr) (*types.TypeName, *types.Func) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, nil
	}
	s, ok := t.info.Selections[sel]
	if !ok || s.Kind() != types.MethodVal {
		return nil, nil
	}
	it := t.ifaceOf(t.info.Types[sel.X].Type)
	if it == nil {
		return nil, nil
	}
	m, _ := s.Obj().(*types.Func)
	return it, m
}

// implMethods gives the methods that a call of an interface method can call.
func (t *translator) implMethods(c *ast.CallExpr) []*types.Func {
	it, m := t.ifaceCall(c)
	if it == nil {
		return nil
	}
	var out []*types.Func
	for _, im := range t.implsOf(it) {
		obj, _, _ := types.LookupFieldOrMethod(im.Type(), false, t.pkg, m.Name())
		if f, ok := obj.(*types.Func); ok {
			out = append(out, f)
		}
	}
	return out
}

// implsOf gives the implementations of an interface. The order pass runs
// before interfaceDecl, so it computes them too.
func (t *translator) implsOf(it *types.TypeName) []*types.TypeName {
	if t.impls != nil {
		if im, ok := t.impls[it]; ok {
			return im
		}
	}
	iface := it.Type().Underlying().(*types.Interface)
	var impls []*types.TypeName
	scope := t.pkg.Scope()
	for _, n := range scope.Names() {
		tn, ok := scope.Lookup(n).(*types.TypeName)
		if !ok {
			continue
		}
		named, ok := tn.Type().(*types.Named)
		if !ok || named.TypeParams().Len() > 0 {
			continue
		}
		if _, isStruct := named.Underlying().(*types.Struct); isStruct && types.Implements(named, iface) {
			impls = append(impls, tn)
		}
	}
	return impls
}

// dispatchers gives the dispatchers of the interface methods that fd calls
// and that are not written yet.
func (t *translator) dispatchers(fd *ast.FuncDecl) string {
	var b strings.Builder
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		it, m := t.ifaceCall(c)
		if it == nil {
			return true
		}
		key := it.Name() + "." + m.Name()
		for _, im := range t.implsOf(it) {
			if fn, _, _ := types.LookupFieldOrMethod(im.Type(), true, im.Pkg(), m.Name()); fn != nil {
				if fn, ok := fn.(*types.Func); ok && t.heapFuncs[fn.Origin()] {
					t.heapNeeds(c, "a call through an interface of a method that uses the heap")
					return true
				}
				if fn, ok := fn.(*types.Func); ok && t.inputs[fn.Origin()] {
					t.unsupported(c, "a call of "+it.Name()+"."+m.Name()+" through the interface: the method of "+im.Name()+" reads an input (the clock, a file, a reader, or s == nil for a slice s that can be empty), and the dispatch of a method does not (issue #138)")
					return true
				}
				if fn, ok := fn.(*types.Func); ok && len(t.inout[fn.Origin()]) > 0 {
					// The method gives back the new value of the argument, and
					// the dispatch gives only the results (issue #141).
					t.unsupported(c, "a call of "+it.Name()+"."+m.Name()+" through the interface: the method of "+im.Name()+" writes its slice or pointer parameter (p[i] = v, or r.Read(p)), and the dispatch of a method cannot give the write back")
					return true
				}
			}
		}
		if t.dispatched[key] {
			return true
		}
		t.dispatched[key] = true
		sig := m.Type().(*types.Signature)
		iname := leanName(it.Name())
		// In `def I.M`, Lean reads the name of a struct as the case of I.
		ns := t.ns
		t.ns = it.Type().(*types.Named)
		defer func() { t.ns = ns }()
		var params, binders []string
		for i := 0; i < sig.Params().Len(); i++ {
			p := fmt.Sprintf("a%d", i)
			params = append(params, p)
			binders = append(binders, fmt.Sprintf("(%s : %s)", p, t.leanType(sig.Params().At(i).Type(), c)))
		}
		rt := t.leanType(sig.Results(), c)
		fmt.Fprintf(&b, "\n/-- The dispatch of `%s.%s` to the implementations. -/\n", it.Name(), m.Name())
		fmt.Fprintf(&b, "@[spec] def %s.%s (x : %s)", iname, t.methodName(it.Type().(*types.Named), m.Name()), iname)
		for _, bd := range binders {
			b.WriteString(" " + bd)
		}
		fmt.Fprintf(&b, " : GoM %s :=\n  match x with\n", atom(rt))
		b.WriteString("  | .nil => throw (.panic \"invalid memory address or nil pointer dereference\")\n")
		for _, im := range t.implsOf(it) {
			call := leanName(im.Name()) + "." + t.methodName(im.Type().(*types.Named), m.Name()) + " v"
			for _, p := range params {
				call += " " + p
			}
			fmt.Fprintf(&b, "  | .%s v => %s\n", leanName(im.Name()), call)
		}
		return true
	})
	return b.String()
}

// convertInterface wraps a value in a case of a local interface and rejects
// conversions for which the interface has no case.
func (t *translator) convertInterface(at ast.Node, v string, from, to types.Type) string {
	from, to = types.Unalias(t.substType(from)), types.Unalias(t.substType(to))
	it := t.ifaceOf(to)
	if n, ok := to.(*types.Named); ok && it == nil && types.IsInterface(n) && t.isDep(n.Obj().Pkg()) && !types.Identical(from, to) {
		// The model does not convert to the sum type of another package.
		return t.unsupported(at, "a value of the type "+types.TypeString(from, t.qualifier)+" as the interface "+types.TypeString(to, t.qualifier)+" of another package")
	}
	if a, b := isEmptyStruct(from), isEmptyStruct(to); a != b && it == nil {
		// struct{} and a named type with no fields: the value has no part
		// to keep, but Go evaluates it.
		if _, ok := to.Underlying().(*types.Struct); ok {
			return "((fun _ => (" + t.zero(to, at) + " : " + t.leanType(to, at) + ")) " + atom(v) + ")"
		}
	}
	if it == nil || types.Identical(from, to) {
		return v
	}
	if fi := t.ifaceOf(from); fi != nil {
		// An interface value as another interface (issue #342): the
		// implementations of from implement to, as it has fewer methods.
		arms := "| .nil => " + leanName(it.Name()) + ".nil"
		for _, im := range t.implsOf(fi) {
			n := leanName(im.Name())
			arms += " | ." + n + " v => " + leanName(it.Name()) + "." + n + " v"
		}
		return "(match " + v + " with " + arms + ")"
	}
	for _, im := range t.implsOf(it) {
		if types.Identical(from, im.Type()) {
			return "(" + leanName(it.Name()) + "." + leanName(im.Name()) + " " + atom(v) + ")"
		}
	}
	what := "a value of the type " + types.TypeString(from, t.qualifier) + " as the interface " + it.Name()
	if plainNamed(from) {
		return t.unsupported(at, what+" (the interface has a case for each struct type, and no case for a named type that is not a struct)")
	}
	return t.unsupported(at, what+" (the interface models only nil and non-generic struct values from this package that implement it)")
}
