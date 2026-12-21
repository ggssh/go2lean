package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// encoding/json (issues #475, #358).
//
// The models support plain strings and maps of plain strings. A fresh slice
// of plain strings can be decoded when its uses cannot observe nil or capacity.
// Named values, callback dispatch and other collection element types are
// outside this model. Unmarshal errors are observable only as nil or non-nil.

type jsonInfo struct {
	marshal   map[*ast.CallExpr]string
	unmarshal map[*ast.CallExpr]*stateOp
}

func newJsonInfo() *jsonInfo {
	return &jsonInfo{marshal: map[*ast.CallExpr]string{}, unmarshal: map[*ast.CallExpr]*stateOp{}}
}

// isPlainString tells if ty is the type string (not a named type, and not a
// type with a method).
func isPlainString(ty types.Type) bool {
	b, ok := ty.(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

// jsonShape classifies the concrete value passed through the any parameter.
// Unalias permits aliases of the supported types but not defined types, which
// can have codec methods on the value or its pointer.
func jsonShape(ty types.Type) string {
	switch u := types.Unalias(ty).(type) {
	case *types.Basic:
		if isPlainString(u) {
			return "String"
		}
	case *types.Map:
		if isPlainString(types.Unalias(u.Key())) && isPlainString(types.Unalias(u.Elem())) {
			return "StringMap"
		}
	case *types.Slice:
		if isPlainString(types.Unalias(u.Elem())) {
			return "StringSlice"
		}
	}
	return ""
}

// freshJSONCollection requires a local owned destination with no use before
// decode, and excludes repeated execution of the decode with the same target.
// For slices, only operations on the items are admitted after decode.
func (t *translator) freshJSONCollection(
	c *ast.CallExpr, target *ast.Ident, uses []*ast.Ident, shape string, parent map[ast.Node]ast.Node,
) bool {
	for n := parent[c]; n != nil; n = parent[n] {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt, *ast.FuncLit:
			return false
		}
	}
	obj := t.info.Uses[target]
	var init ast.Expr
	found := false
	for n, p := range parent {
		id, ok := n.(*ast.Ident)
		if !ok || t.info.Defs[id] != obj {
			continue
		}
		switch decl := p.(type) {
		case *ast.ValueSpec:
			if len(decl.Names) == 1 && len(decl.Values) <= 1 {
				found = true
				if len(decl.Values) == 1 {
					init = decl.Values[0]
				}
			}
		case *ast.AssignStmt:
			if decl.Tok == token.DEFINE && len(decl.Lhs) == 1 && len(decl.Rhs) == 1 {
				found, init = true, decl.Rhs[0]
			}
		}
		break
	}
	if !found {
		return false
	}
	if init != nil {
		lit, ok := ast.Unparen(init).(*ast.CompositeLit)
		if !ok || (shape == "StringSlice" && len(lit.Elts) != 0) {
			return false
		}
	}
	for _, use := range uses {
		if use == target {
			continue
		}
		if use.Pos() < c.End() {
			return false
		}
		var expr ast.Node = use
		for p, ok := parent[expr].(*ast.ParenExpr); ok; p, ok = parent[expr].(*ast.ParenExpr) {
			expr = p
		}
		if shape == "StringMap" {
			if p, ok := parent[expr].(*ast.UnaryExpr); ok && p.Op == token.AND {
				return false
			}
			continue
		}
		switch p := parent[expr].(type) {
		case *ast.RangeStmt:
			if p.X == expr {
				continue
			}
		case *ast.IndexExpr:
			if p.X == expr {
				continue
			}
		case *ast.CallExpr:
			if isBuiltinCall(t.info, p, "len") && len(p.Args) == 1 && p.Args[0] == expr {
				continue
			}
		}
		return false
	}
	return true
}

func (t *translator) checkJson() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "encoding/json" {
			uses = true
		}
	}
	if !uses {
		return
	}
	reject := func(n ast.Node, why string) {
		t.unsupportedFix(n, "encoding/json "+why, why,
			"Use json.Marshal of a plain string or map[string]string, or json.Unmarshal into a local string or a fresh local map[string]string or []string. Unmarshal errors can only be compared with nil (issue #475).")
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || (fd.Doc != nil && docHas(fd.Doc, "//lean:trusted")) {
				continue
			}
			parent := map[ast.Node]ast.Node{}
			var stack []ast.Node
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if n == nil {
					stack = stack[:len(stack)-1]
					return true
				}
				if len(stack) > 0 {
					parent[n] = stack[len(stack)-1]
				} else {
					parent[n] = fd
				}
				stack = append(stack, n)
				return true
			})
			uses := func(v types.Object) []*ast.Ident {
				var out []*ast.Ident
				ast.Inspect(fd.Body, func(n ast.Node) bool {
					if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == v {
						out = append(out, id)
					}
					return true
				})
				return out
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				c, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				switch {
				case isPkgFunc(t.info, c, "encoding/json", "Marshal") && len(c.Args) == 1:
					shape := jsonShape(t.typeOf(c.Args[0]))
					if shape != "String" && shape != "StringMap" {
						reject(c, "json.Marshal requires a plain string or map[string]string (other types can have a different encoding or invoke codec methods)")
						return true
					}
					t.json.marshal[c] = shape
				case isPkgFunc(t.info, c, "encoding/json", "Unmarshal") && len(c.Args) == 2:
					u, isAddr := ast.Unparen(c.Args[1]).(*ast.UnaryExpr)
					var id *ast.Ident
					if isAddr && u.Op == token.AND {
						id, _ = ast.Unparen(u.X).(*ast.Ident)
					}
					var v types.Object
					if id != nil {
						v = t.info.Uses[id]
					}
					var shape string
					if v != nil {
						shape = jsonShape(v.Type())
					}
					if shape == "" {
						reject(c, "json.Unmarshal requires &s for a local string, map[string]string or []string (other types can have a different decoding or invoke codec methods)")
						return true
					}
					if v.Parent() == nil || v.Parent() == t.pkg.Scope() {
						reject(c, "json.Unmarshal into a variable of the package or a field (another function or goroutine can see the write)")
						return true
					}
					if shape != "String" && !t.freshJSONCollection(c, id, uses(v), shape, parent) {
						reject(c, "json.Unmarshal requires a fresh local collection unused before decoding; a decoded slice can only be indexed, ranged over or passed to len")
						return true
					}
					// The error is only compared with nil.
					okErr := false
					switch p := parent[c].(type) {
					case *ast.ExprStmt:
						okErr = true
					case *ast.AssignStmt:
						if p.Tok == token.DEFINE && len(p.Lhs) == 1 && len(p.Rhs) == 1 {
							if eid, ok := p.Lhs[0].(*ast.Ident); ok {
								if eid.Name == "_" {
									okErr = true
								} else if ev := t.info.Defs[eid]; ev != nil {
									okErr = true
									for _, use := range uses(ev) {
										b, isBin := parent[use].(*ast.BinaryExpr)
										other := ast.Expr(nil)
										if isBin {
											other = b.Y
											if b.Y == ast.Expr(use) {
												other = b.X
											}
										}
										if !isBin || (b.Op != token.EQL && b.Op != token.NEQ) || !isNil(t.info, other) {
											okErr = false
										}
									}
								}
							}
						}
					}
					if !okErr {
						reject(c, "the error of json.Unmarshal used other than in a comparison with nil (the model has only whether it is nil)")
						return true
					}
					t.json.unmarshal[c] = &stateOp{typ: "Json", method: "Unmarshal" + shape, recv: id, write: true, args: c.Args[:1]}
				}
				return true
			})
		}
	}
}
