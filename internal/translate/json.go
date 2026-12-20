package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// encoding/json (issues #475, #358).
//
// The model (lean/Go2Lean/Json.lean) is of a plain string: json.Marshal(s) of
// a value of the type string, and json.Unmarshal(data, &s) into a variable of
// the type string that the function owns. A named string type can have a
// MarshalJSON, UnmarshalJSON or MarshalText method that the model does not
// run, and a struct, a map, an interface or a pointer has another encoding,
// so each of them is an error with the reason.
//
// The error of Unmarshal is a placeholder in the model (only whether it is
// nil is known: the text, the type and the offset of Go's SyntaxError or
// UnmarshalTypeError are not), so the program compares it with nil and does
// nothing else with it. The error of Marshal of a string is nil.

type jsonInfo struct {
	marshal   map[*ast.CallExpr]bool
	unmarshal map[*ast.CallExpr]*stateOp
}

func newJsonInfo() *jsonInfo {
	return &jsonInfo{marshal: map[*ast.CallExpr]bool{}, unmarshal: map[*ast.CallExpr]*stateOp{}}
}

// isPlainString tells if ty is the type string (not a named type, and not a
// type with a method).
func isPlainString(ty types.Type) bool {
	b, ok := ty.(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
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
			"The model of encoding/json is of a plain string only: json.Marshal(s) of a value of the type string, and json.Unmarshal(data, &s) into a local string variable, with the error compared with nil only (issue #475)")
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
					at := t.info.Types[c.Args[0]].Type
					if at == nil || !isPlainString(at) {
						reject(c, "json.Marshal of a value that is not of the type string (a named type, a struct, a map or an interface can have a MarshalJSON or MarshalText method, and has another encoding)")
						return true
					}
					t.json.marshal[c] = true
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
					if v == nil || !isPlainString(v.Type()) {
						reject(c, "json.Unmarshal into anything other than &s of a local variable of the type string (a named type, a struct, a map or a pointer can have an UnmarshalJSON method, and has another decoding)")
						return true
					}
					if v.Parent() == nil || v.Parent() == t.pkg.Scope() {
						reject(c, "json.Unmarshal into a variable of the package or a field (another function or goroutine can see the write)")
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
					t.json.unmarshal[c] = &stateOp{typ: "Json", method: "UnmarshalString", recv: id, write: true, args: c.Args[:1]}
				}
				return true
			})
		}
	}
}
