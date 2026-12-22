package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// checkOmittedStorage checks uses outside the proof's dependency graph.
// Such a function can run in Go even when its translation (including its
// alias checks) is dropped. Reject at the storage declaration, so only
// proofs depending on that storage are affected (#723).
func (t *translator) checkOmittedStorage(decls []*ast.GenDecl, allFuncs, sequential, inits []*ast.FuncDecl) {
	// The ordinary package state scan sees allFuncs, including system
	// members. Only sequential functions have parameter write analysis.
	stateScanned := map[*ast.FuncDecl]bool{}
	for _, fd := range allFuncs {
		stateScanned[fd] = true
	}
	analyzed := map[types.Object]bool{}
	trusted := map[types.Object]bool{}
	for _, fd := range sequential {
		fn := t.funcObj(fd)
		analyzed[fn] = true
		for _, dir := range t.directives(fd.Doc) {
			if dir.kind == "trusted" {
				delete(analyzed, fn)
				trusted[fn] = true
			}
		}
	}
	initialized := map[types.Object]bool{}
	for _, fd := range inits {
		for obj := range t.writtenVars(fd.Body) {
			initialized[obj] = true
		}
	}
	vars := map[types.Object]*ast.ValueSpec{}
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			for _, id := range vs.Names {
				if o := t.info.Defs[id]; o != nil && id.Name != "_" {
					vars[o] = vs
				}
			}
		}
	}
	for _, d := range t.scope.decls {
		fd, isFunc := d.node.(*ast.FuncDecl)
		omitted := isFunc && (!stateScanned[fd] || trusted[d.obj]) && (fd.Recv != nil || fd.Name.Name != "init")
		if !omitted && !t.scope.skippable(d.obj) {
			continue
		}
		var writes map[types.Object]bool
		if omitted && fd.Body != nil {
			writes = t.writtenVars(fd.Body)
		}
		var stack []ast.Node
		ast.Inspect(d.node, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok {
				o := t.info.Uses[id]
				if vs := vars[o]; vs != nil && !t.stateRejected[vs] && (writes[o] || t.mayExposeStorage(id, stack, analyzed, initialized)) {
					t.unsupportedIn(vs, fmt.Sprintf("package storage of %s may escape through %s at %s, even if left out of the model (issue #723)", id.Name, d.obj.Name(), t.fset.Position(id.Pos())), issuePkgState)
					t.stateRejected[vs] = true
				}
			}
			stack = append(stack, n)
			return true
		})
	}
}

// Follow a place through projections before deciding whether a copy
// shares memory. Even a scalar can escape by address or a method value,
// and slicing an array shares its backing storage. Fail closed on calls
// and stores unless the operation itself guarantees a detached value.
func (t *translator) mayExposeStorage(e ast.Expr, stack []ast.Node, analyzed, initialized map[types.Object]bool) bool {
	for i := len(stack) - 1; i >= 0; i-- {
		switch x := stack[i].(type) {
		case *ast.ParenExpr:
			e = x
			continue
		case *ast.SelectorExpr:
			if sel := t.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				return true
			}
			e = x
			continue
		case *ast.IndexExpr:
			if x.X != e {
				return false
			}
			e = x
			continue
		case *ast.StarExpr:
			e = x
			continue
		case *ast.SliceExpr:
			if x.X != e {
				return false
			}
			e = x
			continue
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				return true
			}
		case *ast.BinaryExpr:
			return false
		case *ast.ReturnStmt:
			if i > 0 && t.returnsFreshError(stack[i-1], x, e) {
				return false
			}
		case *ast.RangeStmt:
			if x.X == e {
				switch ty := t.info.TypeOf(e).Underlying().(type) {
				case *types.Slice:
					return x.Value != nil && holdsMemory(ty.Elem(), map[types.Type]bool{})
				case *types.Map:
					return x.Key != nil && holdsMemory(ty.Key(), map[types.Type]bool{}) || x.Value != nil && holdsMemory(ty.Elem(), map[types.Type]bool{})
				}
			}
		case *ast.AssignStmt:
			if slices.Contains(x.Lhs, e) {
				return false
			}
		case *ast.CallExpr:
			if id, ok := ast.Unparen(e).(*ast.Ident); ok {
				if obj := t.stateIdent(id); obj != nil && isIOReader(obj.Type()) {
					if capturesReader(stack[:i]) {
						return true
					}
					if t.isModeledReaderUse(x, e) {
						return false
					}
				}
			}
			if t.stateRoot(e) != nil && len(x.Args) > 0 && x.Args[0] == e {
				if isBuiltinCall(t.info, x, "delete") {
					return false
				}
				if isBuiltinCall(t.info, x, "append") && i > 0 {
					if a, ok := stack[i-1].(*ast.AssignStmt); ok && len(a.Lhs) == 1 && a.Rhs[0] == x && sameExpr(a.Lhs[0], e) {
						return false
					}
				}
			}
			// A reachable, checked helper can read a table (e.g. Unicode).
			// Require that it neither writes nor retains or returns the argument.
			if fn := t.calledFunc(x); analyzed[fn] && t.scope.reach[fn] && len(t.inoutOf(fn)) == 0 && t.summaryOf(fn) != nil && !t.callKeeps(x, e) {
				return false
			}
			if isBuiltinCall(t.info, x, "len") || isBuiltinCall(t.info, x, "cap") {
				return false
			}
			switch ty := t.info.TypeOf(e).Underlying().(type) {
			case *types.Slice:
				if isPkgFunc(t.info, x, "slices", "Clone") || isBuiltinCall(t.info, x, "copy") && x.Args[1] == e {
					return holdsMemory(ty.Elem(), map[types.Type]bool{})
				}
			case *types.Map:
				if isPkgFunc(t.info, x, "maps", "Clone") {
					return holdsMemory(ty.Key(), map[types.Type]bool{}) || holdsMemory(ty.Elem(), map[types.Type]bool{})
				}
			}
		}
		break
	}
	if id, ok := e.(*ast.Ident); ok {
		if v, ok := t.info.Uses[id].(*types.Var); ok && !t.isStateObj(v) && !initialized[v] {
			return t.varHoldsMemory(v)
		}
	}
	return holdsMemory(t.info.TypeOf(e), map[types.Type]bool{})
}

// An immediately preceding assignment from errors.New gives a fresh
// immutable error even when the message is not constant.
func (t *translator) returnsFreshError(parent ast.Node, ret *ast.ReturnStmt, e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	if !ok || len(ret.Results) != 1 || !isError(t.info.TypeOf(id)) {
		return false
	}
	b, ok := parent.(*ast.BlockStmt)
	if !ok {
		return false
	}
	j := slices.Index(b.List, ast.Stmt(ret))
	if j <= 0 {
		return false
	}
	a, ok := b.List[j-1].(*ast.AssignStmt)
	if !ok || len(a.Lhs) != 1 || len(a.Rhs) != 1 || !sameExpr(a.Lhs[0], id) {
		return false
	}
	c, ok := a.Rhs[0].(*ast.CallExpr)
	return ok && isErrorsNew(t.info, c)
}

// isModeledReaderUse admits only consumption of an opaque package reader.
// Reading itself is already modeled as a new outcome. Returning or storing
// the interface, passing it to an unchecked reader, or calling a method on it
// is an escape for this guard.
func (t *translator) isModeledReaderUse(call *ast.CallExpr, e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	obj := t.stateIdent(id)
	if obj == nil || !isIOReader(obj.Type()) {
		return false
	}
	if t.isReaderReadArgument(call, e) {
		return true
	}
	fn := t.calledFunc(call)
	if fn == nil || fn.Pkg() != t.pkg {
		return false
	}
	sig := fn.Type().(*types.Signature)
	if fn != fn.Origin() || sig.Recv() != nil || sig.Variadic() || sig.TypeParams().Len() != 0 {
		return false
	}
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		return false
	}
	for i, arg := range call.Args {
		if arg == e && i < sig.Params().Len() {
			param := sig.Params().At(i)
			return isIOReader(param.Type()) && t.onlyReadsReader(fd.Body, param)
		}
	}
	return false
}

func (t *translator) isReaderReadArgument(call *ast.CallExpr, e ast.Expr) bool {
	return len(call.Args) > 0 && call.Args[0] == e &&
		(isPkgFunc(t.info, call, "io", "ReadFull") || isPkgFunc(t.info, call, "io", "ReadAll"))
}

// An opaque reader may be consumed directly by one local helper, as in
// UUID's NewRandomFromReader. Every use must be the first argument of a
// modeled read, checked by the parameter object rather than its spelling.
func (t *translator) onlyReadsReader(body *ast.BlockStmt, param *types.Var) bool {
	var stack []ast.Node
	ok := true
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if id, isID := n.(*ast.Ident); isID && t.info.Uses[id] == param {
			var e ast.Expr = id
			read := false
			for i := len(stack) - 1; i >= 0; i-- {
				if p, isParen := stack[i].(*ast.ParenExpr); isParen {
					e = p
					continue
				}
				if call, isCall := stack[i].(*ast.CallExpr); isCall {
					read = t.isReaderReadArgument(call, e)
				}
				break
			}
			ok = ok && read && !capturesReader(stack)
		}
		stack = append(stack, n)
		return true
	})
	return ok
}

// A reader used in a closure, goroutine or deferred call can be retained
// for a later read. The exception is only for synchronous use.
func capturesReader(stack []ast.Node) bool {
	for _, n := range stack {
		switch n.(type) {
		case *ast.FuncLit, *ast.GoStmt, *ast.DeferStmt:
			return true
		}
	}
	return false
}
