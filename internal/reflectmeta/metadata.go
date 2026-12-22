// Package reflectmeta recognizes the closed metadata forms shared by
// translation and the standard library inventory.
package reflectmeta

import (
	"go/ast"
	"go/token"
	"go/types"
)

// StaticType is the shape of a closed TypeOf operand. Named declarations are
// leaves: their identities do not depend on the availability of their fields
// or methods. An unnamed interface is represented only if it is empty.
type StaticType struct {
	Type      types.Type
	Key, Elem *StaticType
}

// ClosedTypeOf describes the inert operands whose type alone is sufficient
// to translate TypeOf. The top-level operand cannot be an interface: only
// its dynamic type would be observable. Use ConcreteOperand before calling.
func ClosedTypeOf(info *types.Info, e ast.Expr) *StaticType {
	if !InertTypeOperand(info, e) {
		return nil
	}
	ty := types.Default(info.TypeOf(e))
	if ty == nil || types.IsInterface(ty) {
		return nil
	}
	return staticType(ty)
}

func staticType(ty types.Type) *StaticType {
	ty = types.Unalias(ty)
	desc := &StaticType{Type: ty}
	switch t := ty.(type) {
	case *types.Named:
		obj := t.Obj()
		pkg := obj.Pkg()
		if pkg == nil || pkg.Name() == "main" || pkg.Scope().Lookup(obj.Name()) != obj ||
			t.TypeArgs().Len() != 0 || t.TypeParams().Len() != 0 {
			return nil
		}
		switch u := t.Underlying().(type) {
		case *types.Struct, *types.Interface:
			return desc
		case *types.Basic:
			if staticBasic(u) {
				return desc
			}
		}
	case *types.Basic:
		if staticBasic(t) {
			return desc
		}
	case *types.Interface:
		if t.Empty() {
			return desc
		}
	case *types.Pointer:
		desc.Elem = staticType(t.Elem())
	case *types.Slice:
		desc.Elem = staticType(t.Elem())
	case *types.Array:
		desc.Elem = staticType(t.Elem())
	case *types.Map:
		desc.Key, desc.Elem = staticType(t.Key()), staticType(t.Elem())
		if desc.Key == nil {
			return nil
		}
	}
	if desc.Elem != nil {
		return desc
	}
	return nil
}

func staticBasic(t *types.Basic) bool {
	switch t.Kind() {
	case types.Bool, types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr,
		types.Float32, types.Float64, types.String:
		return true
	}
	return false
}

// NamedPointer returns the package-scope named struct or interface reached
// through a concrete pointer. A declaration local to a function can have
// the same package path and name as another declaration. Command
// packages lack a stable runtime package path across build modes.
func NamedPointer(ty types.Type) (*types.Named, bool) {
	ptr, ok := types.Unalias(ty).(*types.Pointer)
	if !ok {
		return nil, false
	}
	n, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || n.TypeArgs().Len() != 0 || n.TypeParams().Len() != 0 {
		return nil, false
	}
	obj := n.Obj()
	if obj.Pkg() == nil || obj.Pkg().Name() == "main" || obj.Pkg().Scope().Lookup(obj.Name()) != obj {
		return nil, false
	}
	switch n.Underlying().(type) {
	case *types.Struct, *types.Interface:
		return n, true
	}
	return nil, false
}

// InertOperand reports whether evaluating e can be erased when only its
// type metadata is observed. The result of new cannot escape this use.
func InertOperand(info *types.Info, e ast.Expr) bool {
	tv := info.Types[e]
	if tv.Value != nil || tv.IsNil() {
		return true
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return false
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok && info.Uses[id] == types.Universe.Lookup("new") {
		return info.Types[c.Args[0]].IsType()
	}
	return info.Types[c.Fun].IsType() && info.Types[c.Args[0]].IsNil()
}

// InertTypeOperand includes zero-element literals whose contents and storage
// cannot be observed by TypeOf. Nonempty literals can run arbitrary code.
func InertTypeOperand(info *types.Info, e ast.Expr) bool {
	if InertOperand(info, e) {
		return true
	}
	e = ast.Unparen(e)
	if addr, ok := e.(*ast.UnaryExpr); ok && addr.Op == token.AND {
		e = ast.Unparen(addr.X)
	}
	lit, ok := e.(*ast.CompositeLit)
	return ok && len(lit.Elts) == 0
}

// ConcreteOperand removes explicit boxes whose only observed property is the
// dynamic type of their value. An empty interface conversion preserves that
// dynamic type and does not add side effects. An unknown interface variable
// remains an interface and is rejected by the caller.
func ConcreteOperand(info *types.Info, e ast.Expr) ast.Expr {
	for {
		call, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || !info.Types[call.Fun].IsType() {
			return e
		}
		ty := info.TypeOf(call)
		if ty == nil {
			return e
		}
		iface, ok := ty.Underlying().(*types.Interface)
		if !ok || !iface.Empty() {
			return e
		}
		e = call.Args[0]
	}
}

// Initializer recognizes a closed TypeOf and optionally one Elem on a
// concrete pointer. The caller also checks the operand's represented type
// set and the variable's immutability and declared type.
func Initializer(info *types.Info, pkg *types.Package, e ast.Expr) (from *ast.CallExpr, elem bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		s := info.Selections[sel]
		if s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 && len(c.Args) == 0 && IsType(s.Recv()) && s.Obj().Name() == "Elem" {
			c, ok = ast.Unparen(sel.X).(*ast.CallExpr)
			if !ok {
				return nil, false
			}
			elem = true
		}
	}
	if len(c.Args) != 1 || !InertTypeOperand(info, ConcreteOperand(info, c.Args[0])) {
		return nil, false
	}
	var obj types.Object
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.SelectorExpr:
		obj = info.Uses[f.Sel]
	case *ast.Ident:
		obj = info.Uses[f]
	}
	f, ok := obj.(*types.Func)
	if !ok || f.Pkg() == nil || f.Pkg() == pkg || f.Pkg().Path() != "reflect" || f.Name() != "TypeOf" || f.Type().(*types.Signature).Recv() != nil {
		return nil, false
	}
	if elem {
		if _, ok := types.Unalias(info.TypeOf(ConcreteOperand(info, c.Args[0]))).(*types.Pointer); !ok {
			return nil, false
		}
	}
	return c, elem
}

// IsType recognizes reflect.Type, including aliases.
func IsType(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect" && n.Obj().Name() == "Type"
}
