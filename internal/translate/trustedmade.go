package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A trusted function that writes a parameter and returns an error is an error
// if the error can hold the parameter (issue #909). This is so in each program
// that declares a type of an error with a place for memory. go2lean does not look
// if the program puts memory in it: it cannot see each way (issue #912). The
// library or another package can call code of the program that makes the error,
// and encoding/json/v2, or a package that uses reflect (also through a
// reflect.Value of an error of encoding/json), can make a value of the type from
// a nil pointer.
//
// The packages of the standard library have such types too
// (json.UnsupportedValueError, exec.ExitError), and almost each program imports
// one. For a program that declares none, go2lean looks at the text of its
// packages: the function is an error if one of them has code that can make such
// an error or put memory in it.

// errorsMade tells if the program can have a value of an error type with memory
// of the program in it.
func (t *translator) errorsMade() bool {
	return t.declaresMemError() || t.makesErrors() ||
		slices.ContainsFunc(t.programImports(), func(p *types.Package) bool { return !t.depModelOfPkg(p, posIn(p)).noErrorsMade })
}

// declaresMemError tells if a package of the program declares a type of
// memError.
func (t *translator) declaresMemError() bool {
	return t.ownMemError() || slices.ContainsFunc(t.programImports(), func(p *types.Package) bool { return !t.depModelOfPkg(p, posIn(p)).noMemError })
}

// ownMemError is declaresMemError for this package. It sees also the types in
// functions, and a struct without a name that embeds an error.
func (t *translator) ownMemError() bool {
	if t.memErrors == nil {
		found := false
		for _, o := range t.info.Defs {
			tn, ok := o.(*types.TypeName)
			found = found || ok && t.memError(tn.Type())
		}
		for e, tv := range t.info.Types {
			_, ok := e.(*ast.StructType)
			found = found || ok && t.memError(tv.Type)
		}
		t.memErrors = &found
	}
	return *t.memErrors
}

// takesCode tells if a parameter of a function with the signature sig can hold
// code of the caller: a function or a value with methods.
func (t *translator) takesCode(sig *types.Signature) bool {
	return slices.ContainsFunc(allParams(sig), func(p *types.Var) bool { return holdsCode(p.Type()) || t.holdsInterface(p.Type()) })
}

// memError tells if ty is a type of an error with a place for memory that is not
// only another error.
func (t *translator) memError(ty types.Type) bool {
	ty = types.Unalias(ty)
	return !types.IsInterface(ty) && !isTypeParam(ty) && t.isErrorType(ty) && takesMemory(ty)
}

// ofMemError tells if ty is a type of memError or a pointer to one.
func (t *translator) ofMemError(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	_, named := types.Unalias(ty).(*types.Named)
	return named && t.memError(ty)
}

// takesMemory tells if a value of type ty can hold memory, other than in an
// error.
func takesMemory(ty types.Type) bool {
	return !opaque(ty) || hiding(ty, func() bool { return false })
}

// makesErrors tells if code of this package makes an error with memory in it. The
// uses of the type that it accepts give only nil, the zero value or an error of
// the library: an empty &E{} is not one, as json.Unmarshal can fill it.
func (t *translator) makesErrors() bool {
	if t.madeErrors == nil {
		made := t.findMadeErrors()
		t.madeErrors = &made
	}
	return *t.madeErrors
}

func (t *translator) findMadeErrors() (made bool) {
	for _, f := range t.files {
		parent := map[ast.Node]ast.Node{}
		var stack []ast.Node
		ast.Inspect(f, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if len(stack) > 0 {
				parent[n] = stack[len(stack)-1]
			}
			stack = append(stack, n)
			return true
		})
		ast.Inspect(f, func(n ast.Node) bool {
			made = made || n != nil && t.makesError(n, parent)
			return !made
		})
	}
	return made
}

// makesError tells if the node n can make an error with memory in it, or put
// memory in one.
func (t *translator) makesError(n ast.Node, parent map[ast.Node]ast.Node) bool {
	switch n := n.(type) {
	case *ast.Ident:
		if inst, ok := t.info.Instances[n]; ok {
			for i := 0; i < inst.TypeArgs.Len(); i++ {
				found := false
				typesIn(inst.TypeArgs.At(i), func(ty types.Type) { found = found || t.ofMemError(ty) })
				if found {
					return true // T(x) in the function can make one
				}
			}
		}
		tn, ok := t.info.Uses[n].(*types.TypeName)
		return ok && t.memError(tn.Type()) && !t.safeMention(n, parent)
	case *ast.AssignStmt:
		for i, l := range n.Lhs {
			id, isIdent := ast.Unparen(l).(*ast.Ident)
			switch {
			case !isIdent:
				if t.putsInError(l) {
					return true
				}
			case id.Name == "_" || !t.ofMemError(t.info.TypeOf(id)):
			case len(n.Lhs) != len(n.Rhs):
				// x, ok = y.(T) is a conversion if T is not the type of x.
				if a, ok := ast.Unparen(n.Rhs[0]).(*ast.TypeAssertExpr); !ok || !types.Identical(t.info.TypeOf(a.Type), t.info.TypeOf(id)) {
					return true
				}
			case !t.sameOrNil(n.Rhs[i], t.info.TypeOf(id)):
				return true // m = s, with s of type []int
			}
		}
	case *ast.RangeStmt:
		for _, l := range []ast.Expr{n.Key, n.Value} {
			if l != nil && t.putsInError(l) {
				return true
			}
		}
	case *ast.UnaryExpr:
		if n.Op != token.AND {
			return false
		}
		if c, ok := parent[n].(*ast.CallExpr); ok {
			if fn := t.callee(c); fn != nil && fn.FullName() == "errors.As" {
				return false // it puts an error of the program there
			}
		}
		return t.putsInError(n.X)
	case *ast.SelectorExpr:
		sel := t.info.Selections[n]
		if sel == nil || sel.Kind() == types.FieldVal {
			return false
		}
		// e.f.set(x) takes the address of e.f, and e.set(x) of a variable e that
		// is not a pointer the address of e.
		recv := sel.Obj().Type().(*types.Signature).Recv()
		p, ok := types.Unalias(recv.Type()).(*types.Pointer)
		_, isPtr := t.info.TypeOf(n.X).Underlying().(*types.Pointer)
		return ok && takesMemory(p.Elem()) && t.inError(n.X) && !(isPtr && t.ofMemError(p.Elem()))
	case *ast.SliceExpr:
		// The slice of an array has the address of the array.
		ty := t.info.TypeOf(n.X).Underlying()
		if p, ok := ty.(*types.Pointer); ok {
			ty = p.Elem().Underlying()
		}
		_, ok := ty.(*types.Array)
		return ok && t.putsInError(n.X)
	case *ast.FuncDecl:
		// errors.As gives the address of a variable to the As methods of the
		// program.
		if n.Recv == nil || n.Name.Name != "As" {
			return false
		}
		ps := t.info.Defs[n.Name].Type().(*types.Signature).Params()
		return ps.Len() == 1 && types.IsInterface(ps.At(0).Type())
	case *ast.CallExpr:
		return t.info.Types[n.Fun].IsBuiltin() && t.ofMemError(t.info.TypeOf(n)) // append, new
	}
	return false
}

// sameOrNil tells if the expression e has the type ty or is nil.
func (t *translator) sameOrNil(e ast.Expr, ty types.Type) bool {
	tv := t.info.Types[e]
	return tv.IsNil() || types.Identical(t.info.TypeOf(e), ty)
}

// putsInError tells if a write to the place e can put memory in an error.
func (t *translator) putsInError(e ast.Expr) bool {
	ty := t.info.TypeOf(e)
	return ty != nil && takesMemory(ty) && t.inError(e)
}

// inError tells if the place e is a value of a type of memError or a part of one.
func (t *translator) inError(e ast.Expr) bool {
	for {
		if t.ofMemError(t.info.TypeOf(e)) {
			return true
		}
		switch x := e.(type) {
		case *ast.ParenExpr:
			e = x.X
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return false
		}
	}
}

// safeMention tells if the use id of the name of a type of memError makes no
// value with memory in it.
func (t *translator) safeMention(id *ast.Ident, parent map[ast.Node]ast.Node) bool {
	var n ast.Node = id
	star := false
	for {
		switch p := parent[n].(type) {
		case *ast.ParenExpr:
			n = p
			continue
		case *ast.StarExpr:
			n, star = p, true
			continue
		case *ast.SelectorExpr: // pkg.E
			n = p
			continue
		case *ast.IndexExpr: // E[int]
			if p.X != n {
				return false
			}
			n = p
			continue
		case *ast.IndexListExpr:
			if p.X != n {
				return false
			}
			n = p
			continue
		case *ast.TypeAssertExpr:
			return p.Type == n
		case *ast.CaseClause:
			return slices.Contains(p.List, n.(ast.Expr))
		case *ast.ValueSpec:
			return p.Type == n && len(p.Values) == 0
		case *ast.CallExpr: // (*E)(nil)
			return p.Fun == n && len(p.Args) == 1 && t.info.Types[p.Args[0]].IsNil()
		case *ast.Field:
			list, ok := parent[p].(*ast.FieldList)
			if !ok || p.Type != n {
				return false
			}
			switch f := parent[list].(type) {
			case *ast.FuncDecl:
				return f.Recv == list
			case *ast.FuncType:
				// A value of another type can be an argument for a type that is
				// not a pointer.
				return star && list != f.TypeParams
			}
			return false
		default:
			return false
		}
	}
}
