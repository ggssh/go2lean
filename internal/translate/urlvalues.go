package translate

import (
	"go/ast"
	"go/types"
)

// url.Values (issues #475, #358).
//
// url.Values is a map from a string to a slice of strings. The model
// (lean/Go2Lean/UrlValues.lean) is a GoMap of Slices, with Get, Has, Encode,
// and Set, Add and Del that give the new map: a call v.Set(k, x) is an
// in-out call of v, as a function that writes a map parameter is. For the
// model to equal Go, the program may not see the memory that the map shares
// with the slices in it, so it uses the type through ParseQuery, URL.Query,
// make, an empty literal and these methods only:
//
//   - v[k] (a read gives the slice that the map holds: a write through it
//     changes the map in Go and not in the model), a range over v with a
//     value, delete(v, k) and clear(v) are rejected: use Get, Has, Set, Add
//     and Del;
//   - a literal with elements (the slices would be shared with the variables
//     that hold them), a conversion from or to another map type, and a
//     pointer *url.Values are rejected.
//
// A copy of a variable that holds the map (w := v) is two names for one map:
// checkAliasing rejects it in a function that writes it, as for any map.
// Passing the map to a function that writes it is an in-out call.

func isUrlValues(ty types.Type) bool {
	if ty == nil {
		return false
	}
	path, name, ptr := sysNamed(ty)
	return path == "net/url" && name == "Values" && !ptr
}

func isUrlValuesPtr(ty types.Type) bool {
	if ty == nil {
		return false
	}
	path, name, ptr := sysNamed(ty)
	return path == "net/url" && name == "Values" && ptr
}

// checkUrlValues applies the rules above to the declarations of the package.
func (t *translator) checkUrlValues() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "net/url" {
			uses = true
		}
	}
	if !uses {
		return
	}
	typ := func(e ast.Expr) types.Type {
		if tv, ok := t.info.Types[e]; ok {
			return tv.Type
		}
		return nil
	}
	reject := func(n ast.Node, what string) {
		t.unsupportedFix(n, "url.Values "+what, what,
			"The model of url.Values has Get, Has, Encode, Set, Add and Del, and the values come from url.ParseQuery, URL.Query, make or an empty literal: the map shares the slices that it holds, and the model has copies (issue #475)")
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.IndexExpr:
					if isUrlValues(typ(n.X)) {
						reject(n, "indexed with [k] (the slice that the map holds is shared with it: use Get, Has, Set, Add or Del)")
					}
				case *ast.RangeStmt:
					if isUrlValues(typ(n.X)) && n.Value != nil {
						reject(n, "ranged over with the slices (they are shared with the map)")
					}
				case *ast.CompositeLit:
					if isUrlValues(typ(n)) && len(n.Elts) > 0 {
						reject(n, "made with a literal that has elements (the slices would be shared with the variables that hold them): make it empty, and use Set and Add")
					}
				case *ast.CallExpr:
					if tv, ok := t.info.Types[n.Fun]; ok && tv.IsType() && len(n.Args) == 1 {
						if from := typ(n.Args[0]); from != nil && !types.Identical(from, tv.Type) && (isUrlValues(from) || isUrlValues(tv.Type)) {
							reject(n, "converted from or to another map type (the two share the map)")
						}
						return true
					}
					if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
						if _, isB := t.info.Uses[id].(*types.Builtin); isB && (id.Name == "delete" || id.Name == "clear") && isUrlValues(typ(n.Args[0])) {
							reject(n, id.Name+" of it (use Del)")
						}
					}
				case *ast.AssignStmt:
					if len(n.Lhs) == len(n.Rhs) {
						for i, l := range n.Lhs {
							lt, rt := typ(l), typ(n.Rhs[i])
							if lt != nil && rt != nil && !types.Identical(lt, rt) && (isUrlValues(lt) || isUrlValues(rt)) {
								if _, isMap := lt.Underlying().(*types.Map); isMap {
									reject(l, "assigned from or to another map type (the two share the map)")
								}
							}
						}
					}
				}
				if e, ok := n.(ast.Expr); ok {
					if ty := typ(e); ty != nil && isUrlValuesPtr(ty) {
						reject(e, "behind a pointer (*url.Values)")
						return false
					}
				}
				return true
			})
		}
	}
}
