package translate

import (
	"go/ast"
	"go/types"
)

// The issues of the library functions that the value model gets wrong when
// an element has an identity or a shared inside.
const (
	issueLibEquality = 517 // slices.Equal, Contains, Index, Compact, maps.Equal on elements with a pointer
	issueLibShallow  = 519 // slices.Clone and the other shallow copies of elements with a slice, a map or a pointer
)

// libEqualFuncs are the library functions that compare elements with ==.
var libEqualFuncs = map[string]bool{
	"slices.Equal": true, "slices.Contains": true, "slices.Index": true,
	"slices.Compact": true, "maps.Equal": true,
}

// libShallowFuncs are the library functions that copy the elements into a
// new slice or map (the ones that work in place, such as slices.Insert, are
// in the rules for append). Go copies each element as a value, so a slice, a map or a pointer in it still points to the same
// memory in both places.
var libShallowFuncs = map[string]bool{
	"slices.Clone": true, "slices.Concat": true, "slices.Repeat": true,
	"slices.Collect": true, "slices.SortedFunc": true, "slices.SortedStableFunc": true, "maps.Clone": true, "maps.Copy": true,
}

// libTypeParts gives the type arguments of a call of a generic function and,
// of the slice and map types among them, the element and the key types.
func (t *translator) libTypeParts(c *ast.CallExpr) []types.Type {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ix.X
	case *ast.IndexListExpr:
		fun = ix.X
	}
	id := identOf(fun)
	if id == nil {
		return nil
	}
	inst, ok := t.info.Instances[id]
	if !ok {
		return nil
	}
	var tps *types.TypeParamList
	if sig, ok := t.info.Uses[id].Type().(*types.Signature); ok {
		tps = sig.TypeParams()
	}
	var parts []types.Type
	for i := 0; i < inst.TypeArgs.Len(); i++ {
		ta := t.substType(inst.TypeArgs.At(i))
		if tps != nil && i < tps.Len() && !isCollection(tps.At(i)) {
			// The element itself: E of Collect[E], which can be a slice
			// (issue #1003), and not S of Clone[S ~[]E].
			parts = append(parts, ta)
			continue
		}
		switch u := ta.Underlying().(type) {
		case *types.Slice:
			parts = append(parts, u.Elem())
		case *types.Map:
			parts = append(parts, u.Key(), u.Elem())
		default:
			parts = append(parts, ta)
		}
	}
	return parts
}

// equalNeedsIdentity tells if == on the type depends on a pointer (or a
// channel or an interface, which can hold one) that the model does not give
// an identity (issue #517): the model compares the pointed-to values.
func (t *translator) equalNeedsIdentity(ty types.Type) bool {
	ty = t.substType(ty)
	if t.keyNeedsPointerIdentity(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Chan, *types.Interface:
		return true
	case *types.Array:
		return u.Len() != 0 && t.equalNeedsIdentity(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if t.equalNeedsIdentity(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// copyShares tells if copying a value of the type as a value leaves two
// places with the same memory: a slice, a map, a pointer to a variable
// (not to a //lean:heap type, which has its address), a channel or an
// interface that can hold one (issue #519). The model copies deeply.
func (t *translator) copyShares(ty types.Type) bool {
	ty = t.substType(ty)
	if _, ok := types.Unalias(ty).(*types.TypeParam); ok {
		return true
	}
	if ty.String() == "error" {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Chan, *types.Interface:
		return true
	case *types.Pointer:
		return !isHeapPtr(ty)
	case *types.Array:
		return u.Len() != 0 && t.copyShares(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if t.copyShares(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// checkLibElems rejects a call of a library function whose model gets the
// elements wrong: an equality on pointers (#517), or a shallow copy of a
// slice, a map or a pointer (#519).
func (t *translator) checkLibElems(c *ast.CallExpr, fn *types.Func) {
	if fn.Pkg() == nil {
		return
	}
	name := fn.Pkg().Path() + "." + fn.Name()
	switch {
	case libEqualFuncs[name]:
		for _, p := range t.libTypeParts(c) {
			if t.equalNeedsIdentity(p) {
				t.unsupportedIn(c, name+" on elements that have a pointer, a channel or an interface that is not of a //lean:heap type (Go compares the addresses, the value model compares the pointed-to values)", issueLibEquality)
				return
			}
		}
	case libShallowFuncs[name]:
		for _, p := range t.libTypeParts(c) {
			if t.copyShares(p) {
				t.unsupportedIn(c, name+" on elements that have a slice, a map, a pointer or an interface (Go copies each element as it is, so both places share the memory of the element; the value model copies it deeply)", issueLibShallow)
				return
			}
		}
	}
}
