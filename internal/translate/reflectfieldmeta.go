package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
)

func directReflectTypeMethod(pkg *types.Package, info *types.Info, c *ast.CallExpr) (ast.Expr, string) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, ""
	}
	s := info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 || s.Obj().Pkg() == pkg || reflectNamed(s.Recv()) != "Type" {
		return nil, ""
	}
	return sel.X, s.Obj().Name()
}

// staticStructMetadata recognizes a struct receiver with a known static
// descriptor. No eligible operand can run user code or dereference a
// runtime pointer.
func staticStructMetadata(pkg *types.Package, info *types.Info, e ast.Expr, typeMethod bool) (*types.Struct, *ast.Ident) {
	if e == nil {
		return nil, nil
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, nil
	}
	constructor := "ValueOf"
	if typeMethod {
		constructor = "TypeOf"
	}
	elem := false
	if typeMethod {
		if recv, name := directReflectTypeMethod(pkg, info, c); name == "Elem" && len(c.Args) == 0 {
			c, ok = ast.Unparen(recv).(*ast.CallExpr)
			if !ok {
				return nil, nil
			}
			elem = true
		}
	} else if v, ok := reflectedPointerInput(pkg, info, c); ok {
		c = v
		elem = true
	}

	if !isImportedSelector(info, c.Fun, "reflect", constructor) || len(c.Args) != 1 {
		return nil, nil
	}
	fun := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	qualifier, ok := fun.X.(*ast.Ident)
	if !ok {
		return nil, nil
	}
	operand := ast.Unparen(c.Args[0])
	ty := info.TypeOf(operand)
	if ty == nil {
		return nil, nil
	}
	switch v := operand.(type) {
	case *ast.UnaryExpr:
		if !elem || v.Op != token.AND {
			return nil, nil
		}
		id, ok := ast.Unparen(v.X).(*ast.Ident)
		if !ok {
			return nil, nil
		}
		if _, ok := info.Uses[id].(*types.Var); !ok {
			return nil, nil
		}
	case *ast.CallExpr:
		// Only the Type (not Value) of a typed nil pointer has a valid Elem.
		if !typeMethod || !elem || len(v.Args) != 1 || !info.Types[v.Fun].IsType() || !info.Types[v.Args[0]].IsNil() {
			return nil, nil
		}
	default:
		return nil, nil
	}
	if elem {
		p, ok := types.Unalias(ty).(*types.Pointer)
		if !ok {
			return nil, nil
		}
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() != pkg || pkg.Scope().Lookup(n.Obj().Name()) != n.Obj() || n.TypeParams().Len() != 0 {
		return nil, nil
	}
	s, ok := n.Underlying().(*types.Struct)
	if !ok {
		return nil, nil
	}
	return s, qualifier
}

// Go can erase an array operand of len or cap when it contains no
// nonconstant calls. Folding a metadata accessor must not turn the
// enclosing operation into a constant and suppress sibling evaluation.
func reflectInArrayLenCap(info *types.Info, stack []ast.Node) bool {
	for _, n := range stack {
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) != 1 || (!isBuiltinCall(info, c, "len") && !isBuiltinCall(info, c, "cap")) {
			continue
		}
		t := info.TypeOf(c.Args[0])
		if t == nil {
			continue
		}
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		if _, ok := t.Underlying().(*types.Array); ok {
			return true
		}
	}
	return false
}

func lowerStaticReflectMetadata(pkg *types.Package, info *types.Info, files []*ast.File, sourcePkgPath string) []func() {
	type edit struct {
		parent           ast.Node
		old, replacement ast.Expr
	}
	var edits []edit
	typedLiteral := func(ty ast.Expr, at ast.Expr, k token.Token, val string) ast.Expr {
		return &ast.CallExpr{Fun: ty, Lparen: at.Pos(), Args: []ast.Expr{&ast.BasicLit{Kind: k, Value: val, ValuePos: at.Pos()}}, Rparen: at.End() - 1}
	}
	for _, file := range files {
		var stack []ast.Node
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if len(stack) > 0 && !reflectInArrayLenCap(info, stack) {
				parent := stack[len(stack)-1]
				switch x := n.(type) {
				case *ast.CallExpr:
					recv, name := directReflectTypeMethod(pkg, info, x)
					typeMethod := name != ""
					if !typeMethod {
						recv, name = directReflectValueMethod(pkg, info, x)
					}
					if !typeMethod && (name == "IsNil" || name == "IsValid") && len(x.Args) == 0 && soleReflectReadPosition(stack) {
						box, _ := ast.Unparen(recv).(*ast.CallExpr)
						op := token.EQL
						if name == "IsValid" && box != nil {
							box, _ = reflectedPointerInput(pkg, info, box)
							op = token.NEQ
						}
						if box != nil && isImportedSelector(info, box.Fun, "reflect", "ValueOf") && len(box.Args) == 1 {
							if ty := info.TypeOf(box.Args[0]); ty != nil {
								if _, ok := types.Unalias(ty).(*types.Pointer); ok {
									if scope := pkg.Scope().Innermost(x.Pos()); scope != nil {
										_, obj := scope.LookupParent("nil", x.Pos())
										if obj == types.Universe.Lookup("nil") {
											edits = append(edits, edit{parent, x, &ast.BinaryExpr{X: box.Args[0], Op: op, OpPos: x.Pos(), Y: &ast.Ident{Name: "nil", NamePos: x.End() - 3}}})
										}
									}
								}
							}
						}
					}

					if name == "NumField" && len(x.Args) == 0 && soleReflectReadPosition(stack) && visibleBasic(pkg, x.Pos(), types.Typ[types.Int]) {
						if s, _ := staticStructMetadata(pkg, info, recv, typeMethod); s != nil {
							edits = append(edits, edit{parent, x, typedLiteral(&ast.Ident{Name: "int", NamePos: x.Pos()}, x, token.INT, strconv.Itoa(s.NumFields()))})
						}
					}
				case *ast.SelectorExpr:
					if x.Sel.Name != "Name" && x.Sel.Name != "Tag" && x.Sel.Name != "PkgPath" && x.Sel.Name != "Type" {
						break
					}
					field, ok := ast.Unparen(x.X).(*ast.CallExpr)
					if !ok || len(field.Args) != 1 {
						break
					}
					source, name := directReflectTypeMethod(pkg, info, field)
					if name != "Field" {
						break
					}
					v := info.Types[field.Args[0]].Value
					if v == nil || v.Kind() != constant.Int {
						break
					}
					index, ok := constant.Int64Val(v)
					if !ok || index < 0 {
						break
					}
					s, qualifier := staticStructMetadata(pkg, info, source, true)
					if s == nil || index >= int64(s.NumFields()) {
						break
					}
					f := s.Field(int(index))
					if x.Sel.Name == "Type" {
						if expr := staticScalarFieldType(pkg, x, qualifier, f.Type()); expr != nil {
							edits = append(edits, edit{parent, x, expr})
						}
						break
					}

					text := f.Name()
					if x.Sel.Name == "Tag" {
						text = s.Tag(int(index))
					}
					if x.Sel.Name == "PkgPath" {
						text = ""
						if !f.Exported() {
							if sourcePkgPath == "" || pkg.Name() == "main" || f.Pkg() != pkg {
								break
							}
							text = sourcePkgPath
						}
					}
					var typ ast.Expr
					if x.Sel.Name == "Tag" {
						typ = &ast.SelectorExpr{X: &ast.Ident{Name: qualifier.Name, NamePos: x.Pos()}, Sel: &ast.Ident{Name: "StructTag", NamePos: x.Pos()}}
					} else {
						if !visibleBasic(pkg, x.Pos(), types.Typ[types.String]) {
							break
						}
						typ = &ast.Ident{Name: "string", NamePos: x.Pos()}
					}
					edits = append(edits, edit{parent, x, typedLiteral(typ, x, token.STRING, strconv.Quote(text))})
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	var undo []func()
	for i := len(edits) - 1; i >= 0; i-- {
		e := edits[i]
		replaceExpr(e.parent, e.old, e.replacement)
		undo = append(undo, func() { replaceExpr(e.parent, e.replacement, e.old) })
	}
	return undo
}

// A scalar field's Type is independent of any instance. Reconstruct its
// TypeOf from a typed zero without loading the field. The lexical lookup
// ensures that a generated type name unambiguously refers to the original.
func staticScalarFieldType(pkg *types.Package, e ast.Expr, reflectPkg *ast.Ident, ty types.Type) ast.Expr {
	original := types.Unalias(ty)
	b, ok := original.Underlying().(*types.Basic)
	if !ok {
		return nil
	}
	if _, supported := reflectBasic[b.Kind()]; !supported {
		return nil
	}
	p := e.Pos()
	name := b.Name()
	if n, ok := original.(*types.Named); ok {
		scope := pkg.Scope().Innermost(p)
		if scope == nil || n.Obj().Pkg() != pkg {
			return nil
		}
		name = n.Obj().Name()
		if _, obj := scope.LookupParent(name, p); obj != n.Obj() {
			return nil
		}
	} else if !visibleBasic(pkg, p, b) {
		return nil
	}
	literal := func(k token.Token, s string) *ast.BasicLit { return &ast.BasicLit{Kind: k, Value: s, ValuePos: p} }
	var z ast.Expr = literal(token.INT, "0")
	switch b.Kind() {
	case types.Bool:
		z = &ast.BinaryExpr{X: z, Op: token.NEQ, OpPos: p, Y: literal(token.INT, "0")}
	case types.String:
		z = literal(token.STRING, strconv.Quote(""))
	}
	typed := &ast.CallExpr{Fun: &ast.Ident{Name: name, NamePos: p}, Lparen: p, Rparen: e.End() - 1, Args: []ast.Expr{z}}
	fn := &ast.SelectorExpr{X: &ast.Ident{Name: reflectPkg.Name, NamePos: p}, Sel: &ast.Ident{Name: "TypeOf", NamePos: p}}
	return &ast.CallExpr{Fun: fn, Lparen: p, Rparen: e.End() - 1, Args: []ast.Expr{typed}}
}
