// Package reflectmeta recognizes the closed metadata forms shared by
// translation and the standard library inventory.
package reflectmeta

import (
	"go/ast"
	"go/types"
)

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
	if len(c.Args) != 1 || !InertOperand(info, ConcreteOperand(info, c.Args[0])) {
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
