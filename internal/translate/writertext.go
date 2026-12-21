package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// constantWriterText folds a single constant named string printed with
// Fprint. Go gives Error precedence over String. Format and effectful
// methods are still checked by checkFmtHooks. Do not evaluate arbitrary
// pure methods here: fmt can recover their panics and print other text.
func (t *translator) constantWriterText(arg ast.Expr) (string, bool) {
	tv := t.info.Types[arg]
	if tv.Value == nil || tv.Value.Kind() != constant.String {
		return "", false
	}
	n, ok := types.Unalias(tv.Type).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || n.TypeParams().Len() != 0 {
		return "", false
	}
	ms := types.NewMethodSet(n)
	if ms.Lookup(nil, "Format") != nil {
		return "", false
	}
	for _, name := range []string{"Error", "String"} {
		sel := ms.Lookup(nil, name)
		if sel == nil {
			continue
		}
		fn := sel.Obj().(*types.Func)
		if !isGoStringMethod(fn) {
			continue
		}
		fd := t.declOf(fn)
		if fd == nil || fd.Body == nil || len(fd.Body.List) != 1 {
			return "", false
		}
		ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 1 {
			return "", false
		}
		recv := fn.Type().(*types.Signature).Recv()
		var text func(ast.Expr) (string, bool)
		text = func(e ast.Expr) (string, bool) {
			e = ast.Unparen(e)
			if v := t.info.Types[e].Value; v != nil && v.Kind() == constant.String {
				return constant.StringVal(v), true
			}
			switch e := e.(type) {
			case *ast.BinaryExpr:
				if e.Op == token.ADD {
					a, x := text(e.X)
					b, y := text(e.Y)
					return a + b, x && y
				}
			case *ast.CallExpr:
				if len(e.Args) == 1 && t.info.Types[e.Fun].IsType() && types.Identical(t.info.TypeOf(e), types.Typ[types.String]) {
					id, ok := ast.Unparen(e.Args[0]).(*ast.Ident)
					if ok && t.info.Uses[id] == recv {
						return constant.StringVal(tv.Value), true
					}
				}
			}
			return "", false
		}
		return text(ret.Results[0])
	}
	return "", false
}
