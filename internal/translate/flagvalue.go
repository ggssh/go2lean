package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// flagStringValue checks that the callbacks are equivalent to those of a
// built-in string flag. Inspect the actual method implementations so no
// callback effects, aliasing, or error paths are lost by that substitution.
func (t *translator) flagStringValue(ty types.Type) bool {
	named, ok := types.Unalias(ty).(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg || named.Underlying() != types.Typ[types.String] || named.TypeParams().Len() != 0 {
		return false
	}
	methods := types.NewMethodSet(types.NewPointer(named))
	if methods.Lookup(nil, "IsBoolFlag") != nil {
		return false
	}
	stringMethod := methods.Lookup(nil, "String")
	setMethod := methods.Lookup(nil, "Set")
	if stringMethod == nil || setMethod == nil {
		return false
	}
	stringFn := stringMethod.Obj().(*types.Func)
	setFn := setMethod.Obj().(*types.Func)
	stringDecl := t.declOf(stringFn)
	setDecl := t.declOf(setFn)
	if stringDecl == nil || stringDecl.Body == nil || len(stringDecl.Body.List) != 1 ||
		setDecl == nil || setDecl.Body == nil || len(setDecl.Body.List) != 2 {
		return false
	}

	ret, ok := stringDecl.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	read := t.flagStringConversion(ret.Results[0], types.Typ[types.String])
	stringSig := stringFn.Type().(*types.Signature)
	if _, ptr := types.Unalias(stringSig.Recv().Type()).(*types.Pointer); ptr {
		read = flagDeref(read)
	}
	if !t.flagVarIdent(read, stringSig.Recv()) {
		return false
	}

	assign, ok := setDecl.Body.List[0].(*ast.AssignStmt)
	if !ok || assign.Tok != token.ASSIGN || len(assign.Lhs) != 1 || len(assign.Rhs) != 1 {
		return false
	}
	setSig := setFn.Type().(*types.Signature)
	if setSig.Params().Len() != 1 || !t.flagVarIdent(flagDeref(assign.Lhs[0]), setSig.Recv()) ||
		!t.flagVarIdent(t.flagStringConversion(assign.Rhs[0], named), setSig.Params().At(0)) {
		return false
	}
	ret, ok = setDecl.Body.List[1].(*ast.ReturnStmt)
	return ok && len(ret.Results) == 1 && isNil(t.info, ret.Results[0])
}

func (t *translator) flagStringConversion(e ast.Expr, want types.Type) ast.Expr {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || !t.info.Types[c.Fun].IsType() || !types.Identical(t.info.TypeOf(c.Fun), want) {
		return nil
	}
	return c.Args[0]
}

func flagDeref(e ast.Expr) ast.Expr {
	if star, ok := ast.Unparen(e).(*ast.StarExpr); ok {
		return star.X
	}
	return nil
}

func (t *translator) flagVarIdent(e ast.Expr, obj types.Object) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && t.info.Uses[id] == obj
}
