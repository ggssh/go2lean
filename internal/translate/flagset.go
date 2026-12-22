package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// Registration and Parse of a local flag.FlagSet (issue #475).
//
// The model (lean/Go2Lean/FlagMutation.lean) is one FlagSet value that holds
// the registered flags and what Parse stored for them. In Go the flag sets
// the destination variables, at the registration (the default) and in every
// Parse, including a Parse that fails half-way. The translator accepts one
// idiom, where the model is exact, and rejects every other registration or
// Parse with the reason:
//
//   - fs := flag.NewFlagSet("name", flag.ContinueOnError) of a local variable
//     (ExitOnError and PanicOnError end or panic in Parse; a policy that is
//     not a constant is unknown);
//   - fs.IntVar, fs.BoolVar and fs.StringVar, as statements of the same block
//     as the NewFlagSet, with the address of a distinct local variable of
//     exactly int, bool or string, and a constant name and usage;
//   - fs.Var can also register a distinct local named string, if its
//     callbacks have exactly the behavior of the built-in string flag;
//   - at most one Parse in that block, with a variable of []string that the
//     function only reads (the set shares the memory of its argument: fs.Args
//     would see a write), or a literal. No other statement between the
//     NewFlagSet and the Parse uses the set or a destination (a read would
//     see the default, as Go does, but a write would be lost at the Parse);
//   - the error of Parse is compared with nil or flag.ErrHelp (== or errors.Is)
//     and nothing else (its text is not modelled);
//   - the set is used only by those calls and by Args, NArg, Arg, Parsed,
//     Name and NFlag; the destinations are not used by a closure, and their
//     address is taken only by the registration.
//
// The text that a failed Parse writes to os.Stderr is not modelled, as in the
// library model. An observation of it through Usage, SetOutput or Output is
// rejected (flagcheck.go, expr.go).
type flagMutInfo struct {
	regs   map[*ast.CallExpr]*flagReg
	parses map[*ast.CallExpr]*flagParse
}

type flagReg struct {
	kind             string // "Int", "Bool" or "String"
	fs, dest         ast.Expr
	name, def, usage ast.Expr
}

type flagParse struct {
	fs    ast.Expr
	args  ast.Expr
	dests []*flagReg
}

func newFlagMutInfo() *flagMutInfo {
	return &flagMutInfo{regs: map[*ast.CallExpr]*flagReg{}, parses: map[*ast.CallExpr]*flagParse{}}
}

var flagMutReaders = map[string]bool{"Args": true, "NArg": true, "Arg": true, "Parsed": true, "Name": true, "NFlag": true}

// isImportedSelector checks the package object denoted by the qualifier.
func isImportedSelector(info *types.Info, e ast.Expr, path, name string) bool {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != name {
		return false
	}
	id, ok := sel.X.(*ast.Ident)
	if !ok {
		return false
	}
	pkg, ok := info.Uses[id].(*types.PkgName)
	obj := info.Uses[sel.Sel]
	return ok && pkg.Imported().Path() == path && obj != nil && obj.Pkg() == pkg.Imported()
}

// flagMethod gives the method name if c is a call of a method of *flag.FlagSet
// on a selector of the receiver.
func (t *translator) flagMethod(c *ast.CallExpr) (string, *ast.SelectorExpr, bool) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", nil, false
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 || s.Obj().Pkg() == t.pkg {
		return "", nil, false
	}
	if path, name, ptr := sysNamed(t.info.Types[sel.X].Type); path == "flag" && name == "FlagSet" && ptr {
		return sel.Sel.Name, sel, true
	}
	return "", nil, false
}

func (t *translator) checkFlagMut() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "flag" {
			uses = true
		}
	}
	if !uses {
		return
	}
	reject := func(n ast.Node, what string) {
		fix := "Use a local fs := flag.NewFlagSet(name, flag.ContinueOnError), fs.IntVar, fs.BoolVar or fs.StringVar with the address of a local variable and constant name and usage, then one fs.Parse(args) in the same block, and compare its error only with nil or flag.ErrHelp (issue #475)"
		if c, ok := n.(*ast.CallExpr); ok {
			if name, _, ok := t.flagMethod(c); ok && name == "Var" {
				fix = "Use fs.Var(&x, name, usage) in the block of a local flag.NewFlagSet with flag.ContinueOnError, before its Parse. Give it constant name and usage strings and a distinct local x of a named string type T. Implement String as a conversion of the receiver contents to string, and Set(s) as *x = T(s) followed by return nil. Leave IsBoolFlag undefined."
			}
		}
		t.unsupportedFix(n, "flag.FlagSet registration or Parse "+what, what, fix)
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || (fd.Doc != nil && docHas(fd.Doc, "//lean:trusted")) {
				continue
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch b := n.(type) {
				case *ast.BlockStmt:
					t.flagList(fd, b.List, reject)
				case *ast.CaseClause:
					t.flagList(fd, b.Body, reject)
				case *ast.CommClause:
					t.flagList(fd, b.Body, reject)
				}
				return true
			})
			// A call that no group took.
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				c, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				switch m, _, ok := t.flagMethod(c); {
				case !ok:
				case m == "IntVar" || m == "BoolVar" || m == "StringVar" || m == "Var":
					if t.flagMut.regs[c] == nil {
						reject(c, "of "+m+" that is not a statement of the block of a local flag.NewFlagSet(name, flag.ContinueOnError) before its Parse")
					}
				case m == "Parse":
					if t.flagMut.parses[c] == nil {
						reject(c, "of Parse that is not a statement of the block of a local flag.NewFlagSet(name, flag.ContinueOnError), or that follows another Parse")
					}
				}
				return true
			})
		}
	}
}

// flagList looks for a local flag set in a list of statements.
func (t *translator) flagList(fd *ast.FuncDecl, list []ast.Stmt, reject func(ast.Node, string)) {
	for i, s := range list {
		as, ok := s.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			continue
		}
		c, ok := ast.Unparen(as.Rhs[0]).(*ast.CallExpr)
		if !ok || !isImportedSelector(t.info, c.Fun, "flag", "NewFlagSet") || len(c.Args) != 2 {
			continue
		}
		id, ok := as.Lhs[0].(*ast.Ident)
		if !ok {
			continue
		}
		if v := t.info.Types[c.Args[1]].Value; v == nil || v.Kind() != constant.Int || constant.Compare(v, token.NEQ, constant.MakeInt64(0)) {
			reject(c.Args[1], "of a flag set whose error handling is not flag.ContinueOnError (the others exit or panic in Parse)")
			continue
		}
		t.flagGroup(fd, id, list[i+1:], reject)
	}
}

func (t *translator) flagGroup(fd *ast.FuncDecl, fsID *ast.Ident, rest []ast.Stmt, reject func(ast.Node, string)) {
	fsObj := t.info.Defs[fsID]
	if fsObj == nil {
		return
	}
	mentions := func(n ast.Node, objs map[types.Object]bool) bool {
		found := false
		ast.Inspect(n, func(m ast.Node) bool {
			if id, ok := m.(*ast.Ident); ok && objs[t.info.Uses[id]] {
				found = true
			}
			return !found
		})
		return found
	}
	watch := map[types.Object]bool{fsObj: true}
	destObjs := map[types.Object]bool{}
	var regs []*flagReg
	var parse *flagParse
	var errID *ast.Ident
	local := func(o types.Object) bool {
		return o != nil && o.Pos() > fd.Body.Lbrace && o.Pos() < fd.Body.Rbrace
	}
loop:
	for _, s := range rest {
		var call *ast.CallExpr
		switch x := s.(type) {
		case *ast.ExprStmt:
			call, _ = ast.Unparen(x.X).(*ast.CallExpr)
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				call, _ = ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
				errID, _ = x.Lhs[0].(*ast.Ident)
			}
		case *ast.IfStmt:
			if as, ok := x.Init.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
				call, _ = ast.Unparen(as.Rhs[0]).(*ast.CallExpr)
				errID, _ = as.Lhs[0].(*ast.Ident)
			}
		}
		m, sel, ok := token.NoPos, (*ast.SelectorExpr)(nil), false
		_ = m
		var name string
		if call != nil {
			name, sel, ok = t.flagMethod(call)
			if ok {
				if id, isID := ast.Unparen(sel.X).(*ast.Ident); !isID || t.info.Uses[id] != fsObj {
					ok = false
				}
			}
		}
		if !ok {
			errID = nil
			if mentions(s, watch) {
				break loop // used by something else: the scan below says how
			}
			continue
		}
		switch name {
		case "IntVar", "BoolVar", "StringVar", "Var":
			custom := name == "Var"
			usageArg := 3
			if custom {
				usageArg = 2
			}
			if _, isExpr := s.(*ast.ExprStmt); !isExpr || len(call.Args) != usageArg+1 {
				reject(call, "of "+name+" that is not a statement with separate registration arguments")
				return
			}
			kind := name[:len(name)-len("Var")]
			u, isAddr := ast.Unparen(call.Args[0]).(*ast.UnaryExpr)
			if !isAddr || u.Op != token.AND {
				reject(call, "of "+name+" whose destination is not the address of a local variable")
				return
			}
			did, isID := ast.Unparen(u.X).(*ast.Ident)
			var dobj types.Object
			if isID {
				dobj = t.info.Uses[did]
			}
			var def ast.Expr
			if custom {
				kind = "String"
				if !local(dobj) || destObjs[dobj] || !t.flagStringValue(dobj.Type()) {
					reject(call, "of Var without a distinct local named string whose String returns its contents and Set only stores the argument and returns nil, with no IsBoolFlag method")
					return
				}
				def = did // Var records String() and leaves the destination unchanged.
			} else {
				bt, _ := types.Unalias(types.Default(t.info.TypeOf(u.X))).(*types.Basic)
				want := map[string]types.BasicKind{"Int": types.Int, "Bool": types.Bool, "String": types.String}[kind]
				if !local(dobj) || bt == nil || bt.Kind() != want || t.info.TypeOf(u.X) != bt || destObjs[dobj] {
					reject(call, "of "+name+" whose destination is not a distinct local variable of exactly type "+map[string]string{"Int": "int", "Bool": "bool", "String": "string"}[kind])
					return
				}
				def = call.Args[2]
				if mentions(def, watch) {
					reject(call, "of "+name+" with a default that uses the set or a destination")
					return
				}
			}
			if t.info.Types[call.Args[1]].Value == nil || t.info.Types[call.Args[usageArg]].Value == nil {
				reject(call, "of "+name+" with a name or usage that is not a constant")
				return
			}
			r := &flagReg{kind: kind, fs: sel.X, dest: did, name: call.Args[1], def: def, usage: call.Args[usageArg]}
			regs = append(regs, r)
			destObjs[dobj] = true
			watch[dobj] = true
			t.flagMut.regs[call] = r
		case "Parse":
			if len(call.Args) != 1 {
				return
			}
			if !t.flagArgsOK(fd, call.Args[0]) {
				reject(call.Args[0], "of Parse whose argument is not a variable that the function only reads, or a literal (the set shares its memory)")
				return
			}
			if _, isIf := s.(*ast.IfStmt); !isIf {
				if as, isAs := s.(*ast.AssignStmt); isAs && errID == nil {
					_ = as
				}
			}
			parse = &flagParse{fs: sel.X, args: call.Args[0], dests: regs}
			t.flagMut.parses[call] = parse
			break loop
		default:
			errID = nil
			break loop
		}
		errID = nil
	}
	// Uses of the set and of the destinations in the whole function.
	var errObj types.Object
	if parse != nil && errID != nil {
		errObj = t.info.Defs[errID]
	}
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		obj := t.info.Uses[id]
		if obj == nil || !(watch[obj] || (errObj != nil && obj == errObj)) {
			return true
		}
		parent := func(k int) ast.Node {
			if len(stack) > k {
				return stack[len(stack)-1-k]
			}
			return nil
		}
		for _, a := range stack {
			if _, isLit := a.(*ast.FuncLit); isLit {
				reject(id, "that uses "+id.Name+" in a function literal")
				return true
			}
		}
		switch {
		case obj == fsObj:
			sel, ok := parent(1).(*ast.SelectorExpr)
			c, isCall := parent(2).(*ast.CallExpr)
			if !ok || !isCall || sel.X != n || c.Fun != sel {
				reject(id, "that uses the flag set other than by its methods")
				return true
			}
			if flagMutReaders[sel.Sel.Name] {
				return true
			}
			if t.flagMut.regs[c] == nil && t.flagMut.parses[c] == nil {
				return true // reported as a call that no group took
			}
		case errObj != nil && obj == errObj:
			if !t.flagErrUse(parent(1), id) {
				reject(id, "that uses the error of Parse other than to compare it with nil or flag.ErrHelp (its text is not modelled)")
			}
		default: // a destination
			k := 1
			for _, paren := parent(k).(*ast.ParenExpr); paren; _, paren = parent(k).(*ast.ParenExpr) {
				k++
			}
			switch u := parent(k).(type) {
			case *ast.UnaryExpr:
				if u.Op != token.AND {
					break
				}
				k++
				for _, paren := parent(k).(*ast.ParenExpr); paren; _, paren = parent(k).(*ast.ParenExpr) {
					k++
				}
				c, isCall := parent(k).(*ast.CallExpr)
				if !isCall || t.flagMut.regs[c] == nil || t.flagMut.regs[c].dest != n {
					reject(id, "that takes the address of "+id.Name+" other than in the registration")
				}
			case *ast.SelectorExpr:
				if sel := t.info.Selections[u]; sel != nil && sel.Kind() == types.MethodVal {
					recv := sel.Obj().Type().(*types.Signature).Recv()
					if _, ptr := types.Unalias(recv.Type()).(*types.Pointer); ptr {
						reject(id, "that takes the address of "+id.Name+" as a method receiver")
					}
				}
			}
		}
		return true
	})
}

// flagArgsOK tells if the argument of Parse is a literal or a variable of the
// function that the function only reads.
func (t *translator) flagArgsOK(fd *ast.FuncDecl, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return true
	case *ast.Ident:
		obj := t.info.Uses[x]
		if v, ok := obj.(*types.Var); !ok || v.Parent() == t.pkg.Scope() || v.IsField() {
			return false
		}
		ok := true
		var stack []ast.Node
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, n)
			id, isID := n.(*ast.Ident)
			if !isID || t.info.Uses[id] != obj || len(stack) < 2 {
				return true
			}
			switch p := stack[len(stack)-2].(type) {
			case *ast.CallExpr:
				if p.Fun == n {
					ok = false
				} else if fid, isF := ast.Unparen(p.Fun).(*ast.Ident); isF {
					if b, isB := t.info.Uses[fid].(*types.Builtin); !isB || b.Name() != "len" {
						ok = false
					}
				} else if m, _, isM := t.flagMethod(p); !isM || m != "Parse" {
					ok = false
				}
			case *ast.IndexExpr:
				if len(stack) < 3 {
					ok = false
					break
				}
				switch g := stack[len(stack)-3].(type) {
				case *ast.AssignStmt:
					for _, l := range g.Lhs {
						if l == p {
							ok = false
						}
					}
				case *ast.IncDecStmt, *ast.UnaryExpr:
					ok = false
				}
			case *ast.RangeStmt:
				if p.X != n {
					ok = false
				}
			default:
				ok = false
			}
			return true
		})
		return ok
	}
	return false
}

// flagErrUse tells if the parent of an use of the error of Parse compares it
// with nil or flag.ErrHelp.
func (t *translator) flagErrUse(parent ast.Node, id *ast.Ident) bool {
	help := func(e ast.Expr) bool {
		if isNil(t.info, e) {
			return true
		}
		return isImportedSelector(t.info, e, "flag", "ErrHelp")
	}
	switch p := parent.(type) {
	case *ast.BinaryExpr:
		if p.Op != token.EQL && p.Op != token.NEQ {
			return false
		}
		if p.X == ast.Expr(id) {
			return help(p.Y)
		}
		return help(p.X)
	case *ast.CallExpr:
		return isImportedSelector(t.info, p.Fun, "errors", "Is") && len(p.Args) == 2 && p.Args[0] == ast.Expr(id) && help(p.Args[1])
	}
	return false
}

// flagMutOp gives the operation of a registration or a Parse that
// checkFlagMut accepted.
func (t *translator) flagMutOp(c *ast.CallExpr) *stateOp {
	if r := t.flagMut.regs[c]; r != nil {
		return &stateOp{typ: "FlagSet", method: r.kind + "Var", recv: r.dest, also: r.fs, write: true, reg: r}
	}
	if p := t.flagMut.parses[c]; p != nil {
		op := &stateOp{typ: "FlagSet", method: "Parse", recv: p.fs, write: true, parse: p}
		for _, d := range p.dests {
			op.extra = append(op.extra, d.dest)
		}
		return op
	}
	return nil
}

// flagMutTerm is the model of a registration or a Parse.
func (f *funcCtx) flagMutTerm(op *stateOp) string {
	fs := "(← Ptr.get " + atom(f.value(op.fsExpr())) + ")"
	ty := map[string]types.Type{"Int": types.Typ[types.Int], "Bool": types.Typ[types.Bool], "String": types.Typ[types.String]}
	if r := op.reg; r != nil {
		return "(do let r ← Std.flagMut" + r.kind + "Var " + fs + " " + atom(f.valueAs(r.name, types.Typ[types.String])) + " " +
			atom(f.valueAs(r.def, ty[r.kind])) + " " + atom(f.valueAs(r.usage, types.Typ[types.String])) + "; pure (r.1, some r.2))"
	}
	p := op.parse
	s := "(do let r ← Std.flagMutParse " + fs + " " + atom(f.valueAs(p.args, types.NewSlice(types.Typ[types.String]))) + "; pure (r.1, some r.2"
	for _, d := range p.dests {
		s += ", Std.flagMut" + d.kind + " r.2 " + atom(f.valueAs(d.name, types.Typ[types.String])) + " " + atom(f.value(d.dest))
	}
	return s + "))"
}

func (op *stateOp) fsExpr() ast.Expr {
	if op.reg != nil {
		return op.reg.fs
	}
	return op.parse.fs
}
