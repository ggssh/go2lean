package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

type reflectFieldHandle struct {
	init   *ast.AssignStmt
	block  *ast.BlockStmt
	owner  ast.Node
	field  *ast.SelectorExpr
	member *types.Var
	bad    bool
}

// reflectOwner finds the lexical function without assuming its body is at
// package scope. A captured handle cannot be replaced by a new local read.
func reflectOwner(stack []ast.Node) ast.Node {
	for i := len(stack) - 1; i >= 0; i-- {
		switch stack[i].(type) {
		case *ast.FuncDecl, *ast.FuncLit:
			return stack[i]
		}
	}
	return nil
}

func findReflectHandles(pkg *types.Package, info *types.Info, files []*ast.File) map[types.Object]*reflectFieldHandle {
	handles := map[types.Object]*reflectFieldHandle{}
	for _, file := range files {
		var stack []ast.Node
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if a, ok := n.(*ast.AssignStmt); ok && a.Tok == token.DEFINE && len(a.Lhs) == 1 && len(a.Rhs) == 1 && len(stack) > 0 {
				block, inBlock := stack[len(stack)-1].(*ast.BlockStmt)
				id, isID := a.Lhs[0].(*ast.Ident)
				if inBlock && isID && id.Name != "_" {
					if fld, member, live := localReflectField(pkg, info, a.Rhs[0]); live && fld != nil {
						handles[info.Defs[id]] = &reflectFieldHandle{a, block, reflectOwner(stack), fld, member, false}
					}
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	return handles
}

func sameReflectRoot(pkg *types.Package, info *types.Info, root *ast.Ident, pos token.Pos) bool {
	scope := pkg.Scope().Innermost(pos)
	if scope == nil {
		return false
	}
	_, obj := scope.LookupParent(root.Name, pos)
	return obj != nil && obj == info.Uses[root]
}

// lowerLocalReflectFields replaces an immediate scalar observation or update
// of an owned local struct field with the equivalent ordinary Go operation.
// The caller type-checks the rewritten package so its normal alias, effect
// and assignment analyses see the selected field. An addressable handle bound
// to a local may survive across ordinary writes if every use is a supported
// read or update and the root is still visible at each use.
func lowerLocalReflectFields(pkg *types.Package, info *types.Info, files []*ast.File, sourcePkgPath string) func() {
	hasReflect := false
	// The concurrency translator has separate rules for captured places
	// and races. Do not change its input or the inputs of its callees.
	for _, file := range files {
		for _, group := range file.Comments {
			for _, c := range group.List {
				directive, _, _ := strings.Cut(c.Text, " ")
				if directive == "//lean:system" {
					return nil
				}
			}
		}
	}
	for _, imp := range pkg.Imports() {
		if imp.Path() == "reflect" {
			hasReflect = true
			break
		}
	}
	if !hasReflect {
		return nil
	}
	type edit struct {
		call          *ast.CallExpr
		parent, grand ast.Node
		field         *ast.SelectorExpr
		value         ast.Expr
		cast          *types.Basic
		set           bool
		handle        *reflectFieldHandle
	}
	var edits []edit
	handles := findReflectHandles(pkg, info, files)
	allowed := map[*ast.Ident]bool{}
	for _, file := range files {
		var stack []ast.Node
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if call, ok := n.(*ast.CallExpr); ok && len(stack) >= 2 {
				recv, name := directReflectValueMethod(pkg, info, call)
				field, ty, addressable := localReflectField(pkg, info, recv)
				var handle *reflectFieldHandle
				var use *ast.Ident
				if id, ok := ast.Unparen(recv).(*ast.Ident); ok {
					if h := handles[info.Uses[id]]; h != nil && h.owner == reflectOwner(stack) {
						root := h.field.X.(*ast.Ident)
						if sameReflectRoot(pkg, info, root, id.Pos()) {
							handle, use = h, id
							field = &ast.SelectorExpr{X: &ast.Ident{Name: root.Name, NamePos: id.Pos()}, Sel: &ast.Ident{Name: h.member.Name(), NamePos: id.End()}}
							ty, addressable = h.member, true
						}
					}
				}
				if field != nil && addressable {
					parent, grand := stack[len(stack)-1], stack[len(stack)-2]
					if (name == "CanAddr" || name == "CanSet" || name == "CanInterface") && len(call.Args) == 0 &&
						soleReflectReadPosition(stack) && visibleBasic(pkg, call.Pos(), types.Typ[types.Bool]) {
						op := token.EQL
						if name != "CanAddr" && !ty.Exported() {
							op = token.NEQ
						}
						p := call.Pos()
						compare := &ast.BinaryExpr{X: &ast.BasicLit{Kind: token.INT, Value: "0", ValuePos: p}, Op: op, OpPos: p, Y: &ast.BasicLit{Kind: token.INT, Value: "0", ValuePos: p}}
						edits = append(edits, edit{call: call, parent: parent, field: field, value: compare, cast: types.Typ[types.Bool], handle: handle})
						if use != nil {
							allowed[use] = true
						}
					}

					b, ok := types.Unalias(ty.Type()).(*types.Basic)
					if ok {
						kind := scalarFieldMethod(b)
						if kind != "" && name == kind && len(call.Args) == 0 {
							// A method call has a defined order relative to other
							// calls. Restrict reads to an entire RHS or return value
							// so a sibling call cannot move across the ordinary read.
							if soleReflectReadPosition(stack) {
								target, _ := info.TypeOf(call).(*types.Basic)
								if target != nil && (types.Identical(b, target) || visibleBasic(pkg, call.Pos(), target)) {
									edits = append(edits, edit{call: call, parent: parent, field: field, cast: castField(b, target), handle: handle})
									if use != nil {
										allowed[use] = true
									}
								}
							}
						}
						// A setter statement captures &local and the constant ordinal before
						// evaluating its only argument. Neither capture can panic or move.
						if kind != "" && name == "Set"+kind && len(call.Args) == 1 && addressable && ty.Exported() {
							stmt, isStmt := parent.(*ast.ExprStmt)
							_, inBlock := grand.(*ast.BlockStmt)
							if isStmt && stmt.X == call && inBlock {
								src := types.Default(info.TypeOf(call.Args[0]))
								if src != nil && (types.Identical(src, b) || visibleBasic(pkg, call.Pos(), b)) {
									edits = append(edits, edit{call: call, parent: parent, grand: grand, field: field, cast: castField(src, b), set: true, handle: handle})
									if use != nil {
										allowed[use] = true
									}
								}
							}
						}
					}
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	for id, obj := range info.Uses {
		if h := handles[obj]; h != nil && !allowed[id] {
			h.bad = true
		}
	}
	undo := lowerStaticReflectMetadata(pkg, info, files, sourcePkgPath)
	usedHandles := map[*reflectFieldHandle]bool{}
	for i := len(edits) - 1; i >= 0; i-- {
		e := edits[i]
		if e.handle != nil {
			if e.handle.bad {
				continue
			}
			usedHandles[e.handle] = true
		}
		wrap := func(value ast.Expr) ast.Expr {
			if e.cast == nil {
				return value
			}
			return &ast.CallExpr{Fun: &ast.Ident{Name: e.cast.Name(), NamePos: e.call.Pos()}, Args: []ast.Expr{value}, Lparen: e.call.Lparen, Rparen: e.call.Rparen}
		}
		if e.set {
			block := e.grand.(*ast.BlockStmt)
			for j, s := range block.List {
				if s == e.parent {
					block.List[j] = &ast.AssignStmt{Lhs: []ast.Expr{e.field}, TokPos: e.call.Lparen, Tok: token.ASSIGN, Rhs: []ast.Expr{wrap(reflectSetterArg(info, e.call.Args[0], e.cast))}}
					undo = append(undo, func() { block.List[j] = s })
					break
				}
			}
		} else {
			var value ast.Expr = e.field
			if e.value != nil {
				value = e.value
			}
			replacement := wrap(value)
			replaceExpr(e.parent, e.call, replacement)
			undo = append(undo, func() { replaceExpr(e.parent, replacement, e.call) })
		}
	}
	for h := range usedHandles {
		block := h.block
		for j, s := range block.List {
			if s == h.init {
				old := block.List
				block.List = append(append([]ast.Stmt{}, old[:j]...), old[j+1:]...)
				undo = append(undo, func() { block.List = old })
				break
			}
		}
	}
	if len(undo) == 0 {
		return nil
	}

	return func() {
		for i := len(undo) - 1; i >= 0; i-- {
			undo[i]()
		}
	}
}

func soleReflectReadPosition(stack []ast.Node) bool {
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.ParenExpr:
			continue
		case *ast.AssignStmt:
			if len(p.Rhs) != 1 || len(p.Lhs) != 1 {
				return false
			}
			_, id := ast.Unparen(p.Lhs[0]).(*ast.Ident)
			return id && (p.Tok == token.ASSIGN || p.Tok == token.DEFINE)
		case *ast.ValueSpec:
			return len(p.Values) == 1 && len(p.Names) == 1
		case *ast.ReturnStmt:
			return len(p.Results) == 1
		default:
			return false
		}
	}
	return false
}

// SetInt and SetUint narrow at runtime. An ordinary Go conversion of
// an out-of-range constant is instead a compile error, so narrow the
// constant in the translator before constructing the conversion.
func reflectSetterArg(info *types.Info, arg ast.Expr, dest *types.Basic) ast.Expr {
	if dest == nil {
		return arg
	}
	c := info.Types[arg].Value
	if c == nil || c.Kind() != constant.Int {
		return arg
	}
	var literal string
	switch dest.Kind() {
	case types.Int8, types.Int16, types.Int32:
		n, ok := constant.Int64Val(c)
		if !ok {
			return arg
		}
		switch dest.Kind() {
		case types.Int8:
			n = int64(int8(n))
		case types.Int16:
			n = int64(int16(n))
		case types.Int32:
			n = int64(int32(n))
		}
		literal = strconv.FormatInt(n, 10)
	case types.Uint8, types.Uint16, types.Uint32:
		n, ok := constant.Uint64Val(c)
		if !ok {
			return arg
		}
		switch dest.Kind() {
		case types.Uint8:
			n = uint64(uint8(n))
		case types.Uint16:
			n = uint64(uint16(n))
		case types.Uint32:
			n = uint64(uint32(n))
		}
		literal = strconv.FormatUint(n, 10)
	default:
		return arg
	}
	text, negative := strings.CutPrefix(literal, "-")
	num := &ast.BasicLit{ValuePos: arg.Pos(), Kind: token.INT, Value: text}
	if negative {
		return &ast.UnaryExpr{OpPos: arg.Pos(), Op: token.SUB, X: num}
	}
	return num
}

func castField(from types.Type, to *types.Basic) *types.Basic {
	if types.Identical(from, to) {
		return nil
	}
	return to
}

func visibleBasic(pkg *types.Package, pos token.Pos, b *types.Basic) bool {
	scope := pkg.Scope().Innermost(pos)
	if scope == nil {
		return false
	}
	_, obj := scope.LookupParent(b.Name(), pos)
	return obj == types.Universe.Lookup(b.Name())
}

func scalarFieldMethod(b *types.Basic) string {
	switch {
	case b.Kind() == types.Bool:
		return "Bool"
	case b.Kind() == types.String:
		return "String"
	case b.Info()&types.IsUnsigned != 0:
		return "Uint"
	case b.Info()&types.IsInteger != 0:
		return "Int"
	}
	return ""
}

func directReflectValueMethod(pkg *types.Package, info *types.Info, c *ast.CallExpr) (ast.Expr, string) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, ""
	}
	selection := info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal || len(selection.Index()) != 1 || selection.Obj().Pkg() == pkg || reflectNamed(selection.Recv()) != "Value" {
		return nil, ""
	}
	return sel.X, selection.Obj().Name()
}

// reflectedPointerInput recognizes an immediate ValueOf followed by
// Elem or Indirect. The caller checks that the ValueOf operand is actually
// a pointer in the admitted domain.
func reflectedPointerInput(pkg *types.Package, info *types.Info, c *ast.CallExpr) (*ast.CallExpr, bool) {
	if arg, name := directReflectValueMethod(pkg, info, c); name == "Elem" && len(c.Args) == 0 {
		v, ok := ast.Unparen(arg).(*ast.CallExpr)
		return v, ok
	}
	if isImportedSelector(info, c.Fun, "reflect", "Indirect") && len(c.Args) == 1 {
		v, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
		return v, ok
	}
	return nil, false
}

func localReflectField(pkg *types.Package, info *types.Info, e ast.Expr) (*ast.SelectorExpr, *types.Var, bool) {
	if e == nil {
		return nil, nil, false
	}
	selectField, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(selectField.Args) != 1 {
		return nil, nil, false
	}
	source, name := directReflectValueMethod(pkg, info, selectField)
	if name != "Field" {
		return nil, nil, false
	}
	index := info.Types[selectField.Args[0]].Value
	if index == nil || index.Kind() != constant.Int {
		return nil, nil, false
	}
	i, ok := constant.Int64Val(index)
	if !ok || i < 0 {
		return nil, nil, false
	}
	op, ok := ast.Unparen(source).(*ast.CallExpr)
	if !ok {
		return nil, nil, false
	}
	addressable := false
	if v, ok := reflectedPointerInput(pkg, info, op); ok {
		op = v
		addressable = true
	}

	if !isImportedSelector(info, op.Fun, "reflect", "ValueOf") || len(op.Args) != 1 {
		return nil, nil, false
	}
	root := ast.Unparen(op.Args[0])
	if addressable {
		addr, ok := root.(*ast.UnaryExpr)
		if !ok || addr.Op != token.AND {
			return nil, nil, false
		}
		root = ast.Unparen(addr.X)
	}
	id, ok := root.(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok || v.Pkg() != pkg || v.Parent() == nil || v.Parent() == pkg.Scope() || v.IsField() {
		return nil, nil, false
	}
	n, ok := types.Unalias(v.Type()).(*types.Named)
	if !ok || n.Obj().Pkg() != pkg || pkg.Scope().Lookup(n.Obj().Name()) != n.Obj() || n.TypeParams().Len() != 0 {
		return nil, nil, false
	}
	s, ok := n.Underlying().(*types.Struct)
	if !ok || i >= int64(s.NumFields()) {
		return nil, nil, false
	}
	f := s.Field(int(i))
	if f.Embedded() || f.Name() == "_" {
		return nil, nil, false
	}
	// Keep the source position at the original operation, with the real
	// local identifier at its normal position for lexical resolution.
	return &ast.SelectorExpr{X: id, Sel: &ast.Ident{Name: f.Name(), NamePos: selectField.End() - token.Pos(len(f.Name()))}}, f, addressable
}
