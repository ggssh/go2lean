package translate

// Package-level variables that change (issue #134, PLAN.md 8.67).
//
// A package-level variable that a function of the package writes is a field
// of the state Mem of the package (heap.go), next to the world of the inputs
// and the stores of the //lean:heap types. A function that reads or writes
// such a variable, or calls a function that does, runs in HeapM Mem, as a
// function of the heap does (findHeap). The other functions do not change:
// a variable that no function writes is still a Lean definition (vars.go).
//
//	structure Mem where
//	  world : World := {}
//	  count : Int64 := (GoM.valueD initVars 0)
//
// The initial value of a field is the value of the variable after its
// declared value and the init functions (init.go): `{}` is the state of the
// package before the first call. A read of the variable is `(← get).count`,
// a write `modify fun st => { st with count := v }`. In a contract the
// variable is a field of the heap h (h0 in old(…)), and the default frame
// says that each variable that the function does not write is the same.
//
// The rules, each to keep the model the same as Go:
//
//   - The memory of a variable is its own: a slice or a map in it is used
//     only by an index, len, cap, delete, a range, a comparison with nil, or
//     an append to itself, and a new value of it is new memory (a literal,
//     make, nil, an append to itself). A copy would share the memory, and
//     the model would copy it (checkStateUses).
//   - Its type has no pointer that is not //lean:heap, no interface other
//     than error, no function and no channel, and its slices and maps hold
//     no slice, map or pointer (stateTypeWhy).
//   - No &v, no call that writes it through an argument, no range that
//     assigns to it, and no range over it whose body writes it.
//   - Go does not fix the order of a read of a variable and a call in one
//     expression: an expression that reads v and calls a function that
//     writes v is an error (checkStateOrder).
//   - Another goroutine can change a variable. A function that uses the
//     variables that change, and locks a mutex, uses an atomic or a channel
//     or starts a goroutine (itself or in a function that it calls), is an
//     error (checkStateSync): after such an acquire, a write of another
//     goroutine can be visible. docs/trust.md has the assumption: the
//     program has no data race, and a library call makes no write of
//     another goroutine to a variable of the package visible.

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"sort"
)

// findStateVars finds the package-level variables that a function of the
// package (other than init) writes: the fields of Mem, in the order of the
// source. A declaration with one of them makes all its names fields. A
// variable of a type of another package (sync, strings.Builder, …) keeps
// the rules of vars.go.
func (t *translator) findStateVars(decls []*ast.GenDecl, funcs []*ast.FuncDecl) {
	t.stateVars = map[types.Object]string{}
	t.stateOrder = nil
	t.stateRejected = map[*ast.ValueSpec]bool{}
	// A variable that another package writes is neither a constant nor a
	// variable of the state of this package (issue #721).
	for vs := range t.checkExternalWrites(decls) {
		t.stateRejected[vs] = true
	}
	written := map[types.Object]bool{}
	for _, fd := range funcs {
		if fd.Body == nil {
			continue
		}
		for o := range t.writtenVars(fd.Body) {
			written[o] = true
		}
	}
	used := map[string]bool{"world": true}
	for _, tn := range t.pkg.Scope().Names() {
		if obj, ok := t.pkg.Scope().Lookup(tn).(*types.TypeName); ok {
			used[storeField(obj)] = true
		}
	}
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			any := false
			for _, n := range vs.Names {
				if o := t.info.Defs[n]; o != nil && written[o] && n.Name != "_" && t.stateEligible(o.Type()) {
					any = true
				}
			}
			if !any {
				continue
			}
			ok := true
			for _, n := range vs.Names {
				o := t.info.Defs[n]
				if o == nil || n.Name == "_" || !t.stateEligible(o.Type()) {
					t.unsupportedIn(vs, "a declaration of package-level variables where one changes and another is _ or has a type of another package (declare them apart)", issuePkgState)
					ok = false
					break
				}
				if why := stateTypeWhy(o.Type(), false); why != "" {
					t.unsupportedIn(n, fmt.Sprintf("the package-level variable %s, which a function changes: %s", n.Name, why), issuePkgState)
					ok = false
				}
			}
			if !ok {
				t.stateRejected[vs] = true
				continue
			}
			for _, n := range vs.Names {
				o := t.info.Defs[n]
				fld := leanField(n.Name)
				for used[fld] {
					fld += "'"
				}
				used[fld] = true
				t.stateVars[o] = fld
				t.stateOrder = append(t.stateOrder, o)
			}
		}
	}
}

// stateEligible tells if a variable of type ty can be a field of Mem: its
// type is not a named type of the standard library (other than error), such
// as a sync.Mutex, an atomic or a strings.Builder, which keep the rules of
// vars.go and sys.go.
func (t *translator) stateEligible(ty types.Type) bool {
	if isError(ty) || isIOReader(ty) {
		return true
	}
	for {
		switch u := types.Unalias(ty).(type) {
		case *types.Pointer:
			ty = u.Elem()
			continue
		case *types.Named:
			p := u.Obj().Pkg()
			return p == nil || p == t.pkg || !isStdPath(p.Path())
		}
		return true
	}
}

// stateTypeWhy says why a package-level variable of type ty cannot be a
// field of Mem, or gives "". inContainer is true for an element of a slice
// or a map: it cannot hold memory that a copy would share.
func stateTypeWhy(ty types.Type, inContainer bool) string {
	if isHeapPtr(ty) {
		return ""
	}
	if heapNamed(ty) != nil {
		return "a value of a //lean:heap type (use a pointer)"
	}
	if isError(ty) || isIOReader(ty) {
		return "" // an io.Reader: checkReaderState limits its uses
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return ""
	case *types.Pointer:
		return "a pointer to a type that is not //lean:heap (the memory that it points to would be shared)"
	case *types.Slice:
		if inContainer {
			return "a slice in a slice or a map (shared memory)"
		}
		return stateTypeWhy(u.Elem(), true)
	case *types.Map:
		if inContainer {
			return "a map in a slice or a map (shared memory)"
		}
		if why := stateTypeWhy(u.Key(), true); why != "" {
			return why
		}
		return stateTypeWhy(u.Elem(), true)
	case *types.Array:
		return stateTypeWhy(u.Elem(), inContainer)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if why := stateTypeWhy(u.Field(i).Type(), inContainer); why != "" {
				return why
			}
		}
		return ""
	case *types.Signature:
		return "a function value"
	case *types.Interface:
		return "an interface other than error"
	case *types.Chan:
		return "a channel"
	}
	return "the type " + ty.String()
}

// sharesMemory tells if a value of type ty holds a slice or a map: a copy of
// it shares memory.
func sharesMemory(ty types.Type) bool {
	if isHeapPtr(ty) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Pointer:
		return true
	case *types.Array:
		return sharesMemory(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if sharesMemory(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// isStateObj tells if obj is a package-level variable that changes.
func (t *translator) isStateObj(obj types.Object) bool {
	_, ok := t.stateVars[obj]
	return ok
}

// stateIdent gives the variable if id names a package-level variable that
// changes.
func (t *translator) stateIdent(id *ast.Ident) types.Object {
	if o := t.info.Uses[id]; o != nil && t.isStateObj(o) {
		return o
	}
	return nil
}

// stateRoot gives the variable that changes at the root of a place that is
// not in the heap of the //lean:heap nodes, or nil.
func (t *translator) stateRoot(l ast.Expr) types.Object {
	id, _ := t.placeRoot(l)
	if id == nil || t.throughHeap(l) {
		return nil
	}
	return t.stateIdent(id)
}

// hasState tells if the package has a state Mem: a //lean:heap type or a
// package-level variable that changes.
func (t *translator) hasState() bool {
	return len(t.heapStores) > 0 || len(t.stateFields()) > 0 || len(t.packageViews) > 0
}

// stateFields gives the variables that are fields of Mem, in the order of
// the source: those with an initial value (initSection).
func (t *translator) stateFields() []types.Object {
	var out []types.Object
	for _, o := range t.stateOrder {
		if _, ok := t.stateInit[o]; ok && !t.scope.dropped[o] {
			out = append(out, o)
		}
	}
	return out
}

// stateField gives the field of Mem of a variable that changes, if obj is
// one here: in an init function the variable is a parameter (f.names).
func (f *funcCtx) stateField(obj types.Object) (string, bool) {
	fld, ok := f.t.stateVars[obj]
	if !ok {
		return "", false
	}
	if _, local := f.names[obj]; local {
		return "", false
	}
	return fld, true
}

// pkgStateRead translates a read of a variable that changes: the field of the
// state now, or of the heap _h of a loop invariant.
func (f *funcCtx) pkgStateRead(id *ast.Ident, fld string) string {
	if f.lit != nil {
		return "sorry" // checkHeapUses gave the error
	}
	if f.fd == nil {
		return f.t.unsupportedIn(id, "a package-level variable that a function changes, read in the value of a package-level variable", issuePkgState)
	}
	if f.pure {
		return "_h." + fld
	}
	return "(← get)." + fld
}

// stateAssign writes value to a place whose root is a variable that
// changes: modify the field of the state. It gives false if the root of l
// is not such a variable.
func (f *funcCtx) stateAssign(l ast.Expr, value string, ind int) bool {
	t := f.t
	if t.throughHeap(l) {
		return false
	}
	id, _ := t.placeRoot(l)
	if id == nil {
		return false
	}
	fld, ok := f.stateField(t.info.Uses[id])
	if !ok {
		return false
	}
	if f.fd == nil || f.lit != nil {
		t.unsupportedIn(l, "a write of a package-level variable in the value of a package-level variable or in a function literal", issuePkgState)
		return true
	}
	if _, isID := ast.Unparen(l).(*ast.Ident); !isID {
		// The index operands of the target first, then the value: Go
		// evaluates them in this order (checkStateOrder rejects a value
		// that changes the variable).
		_, steps, ok := f.path(l, ind)
		if !ok {
			t.unsupported(l, "assignment to this expression")
			return true
		}
		if containsBind(value) {
			tn := f.tmp("v")
			f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(value)))
			value = tn
		}
		cur := f.tmp("cur")
		f.line(ind, fmt.Sprintf("let %s := (← get).%s", cur, fld))
		nv := f.tmp("v")
		f.line(ind, fmt.Sprintf("let %s ← %s", nv, update(cur, steps, value, 0)))
		value = nv
	} else if containsBind(value) {
		tn := f.tmp("v")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(value)))
		value = tn
	}
	if t.opts.Defect == "state-drop-write" {
		// Only for the test that the differential test finds a write of a
		// variable that the model loses.
		f.line(ind, "pure ()")
		return true
	}
	st := f.tmp("mem")
	f.line(ind, fmt.Sprintf("modify fun %s => { %s with %s := %s }", st, st, fld, strip(value)))
	return true
}

// containsBind tells if a Lean term has a nested action (← …).
func containsBind(s string) bool {
	for i := 0; i+3 < len(s); i++ {
		if s[i] == '(' && s[i+1:i+4] == "←" {
			return true
		}
	}
	return false
}

// checkStateUses rejects the uses of the variables that change that the
// model does not have (see the comment at the top of this file).
func (t *translator) checkStateUses(fd *ast.FuncDecl) {
	if len(t.stateVars) == 0 || fd.Body == nil {
		return
	}
	body := fd.Body
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false // checkHeapUses rejects a variable that changes in it
		case *ast.UnaryExpr:
			if n.Op == token.AND && t.stateRoot(n.X) != nil {
				t.unsupportedIn(n, "the address of a package-level variable that a function changes (&v)", issuePkgState)
			}
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if e != nil && t.stateRoot(e) != nil {
						t.unsupportedIn(e, "a range that assigns to a package-level variable that a function changes", issuePkgState)
					}
				}
			}
			if v := t.stateRoot(n.X); v != nil && t.heapEffectOf(n.Body).vars[v] {
				t.unsupportedIn(n, "a range over a package-level variable whose body changes it (Go can see the changes in the next iterations)", issuePkgState)
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				if t.stateRoot(a) != nil {
					t.unsupportedIn(a, "a call that writes a package-level variable that a function changes through an argument", issuePkgState)
				}
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "clear" && len(n.Args) == 1 && t.stateRoot(n.Args[0]) != nil {
					t.unsupportedIn(n, "clear of a package-level variable that a function changes", issuePkgState)
				}
			}
		}
		return true
	})
	t.checkStateMemory(body)
	t.checkStateOrder(body)
	t.checkReaderState(body)
}

// isIOReader tells if ty is io.Reader.
func isIOReader(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "io" && name == "Reader" && !ptr
}

// checkReaderState limits the uses of a package-level io.Reader variable that
// a function changes (issue #489, as `rander` of google/uuid). The model of an
// io.Reader is an opaque source with no identity (Go2Lean.Reader): each read
// takes a new tick of the world. So the variable can be the reader of
// io.ReadFull or io.ReadAll, an argument of a function of the package, and the target of an assignment from a source that
// the model has (crypto/rand.Reader, os.Stdin, or an io.Reader variable or
// parameter). Each other use is an error: a comparison (the model has no
// identity of readers, and no nil reader), a method call (a custom reader can
// have effects that the model does not see), an argument of another function,
// and a store in another place.
func (t *translator) checkReaderState(body ast.Node) {
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		o := t.stateIdent(id)
		if o == nil || !isIOReader(o.Type()) {
			return true
		}
		var parent ast.Node
		for i := len(stack) - 2; i >= 0; i-- {
			if _, ok := stack[i].(*ast.ParenExpr); !ok {
				parent = stack[i]
				break
			}
		}
		ok = false
		switch p := parent.(type) {
		case *ast.CallExpr:
			if len(p.Args) > 0 && ast.Unparen(p.Args[0]) == ast.Expr(id) &&
				(isPkgFunc(t.info, p, "io", "ReadFull") || isPkgFunc(t.info, p, "io", "ReadAll")) {
				ok = true
			}
			// An argument of a function of the package: the reader is a copy
			// of the interface value, as in Go, and the callee has the rules
			// of a function with an io.Reader parameter.
			if callee := t.calledFunc(p); callee != nil && callee.Pkg() == t.pkg {
				params := callee.Type().(*types.Signature).Params()
				for i, a := range p.Args {
					if ast.Unparen(a) == ast.Expr(id) && i < params.Len() && isIOReader(params.At(i).Type()) {
						ok = true
					}
				}
			}
		case *ast.AssignStmt:
			ok = p.Tok == token.ASSIGN && len(p.Lhs) == 1 && len(p.Rhs) == 1 && ast.Unparen(p.Lhs[0]) == ast.Expr(id) && t.readerSource(p.Rhs[0])
		}
		if !ok {
			t.unsupportedIn(id, fmt.Sprintf("the package-level io.Reader variable %s, which a function changes, used other than as the reader of io.ReadFull or io.ReadAll, an io.Reader argument of a function of the package, or as the target of an assignment from crypto/rand.Reader or an io.Reader parameter or variable (a comparison, a method call, an argument of another function and a copy have no model: the reader has no identity)", id.Name), issuePkgState)
		}
		return true
	})
}

// readerSource tells if e is a value that the model has for an io.Reader and
// that can be assigned to a package-level reader: crypto/rand.Reader,
// os.Stdin, or an io.Reader variable (a parameter, a local or a package-level
// reader).
func (t *translator) readerSource(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		if _, isSel := t.info.Selections[x]; isSel {
			return false
		}
		if v, ok := t.info.Uses[x.Sel].(*types.Var); ok && v.Pkg() != nil {
			return v.Pkg().Path() == "crypto/rand" && v.Name() == "Reader"
		}
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		return ok && isIOReader(v.Type())
	}
	return false
}

// checkStateMemory rejects a slice or a map of a variable that changes, used
// other than by an index, len, cap, delete, a range, a comparison with nil or
// an append to itself, and a value of a slice or a map written to it that is
// not new memory (as checkNodeContainers for the nodes of the heap).
func (t *translator) checkStateMemory(body ast.Node) {
	parent := map[ast.Node]ast.Node{}
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		return true
	})
	ok := map[ast.Expr]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if id, isID := ast.Unparen(n.Fun).(*ast.Ident); isID {
				if b, isB := t.info.Uses[id].(*types.Builtin); isB && len(n.Args) > 0 {
					switch b.Name() {
					case "len", "cap", "delete":
						ok[ast.Unparen(n.Args[0])] = true
					}
				}
			}
			if t.readOnlyLibCall(n) {
				// strings.Join(names, ","): a model of the library reads
				// the value, and its result holds no memory.
				for _, a := range n.Args {
					ok[ast.Unparen(a)] = true
				}
			}
		case *ast.AssignStmt:
			if len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					ok[ast.Unparen(l)] = true
					if c, isC := ast.Unparen(n.Rhs[i]).(*ast.CallExpr); isC && len(c.Args) > 0 {
						if id, isID := ast.Unparen(c.Fun).(*ast.Ident); isID {
							if b, isB := t.info.Uses[id].(*types.Builtin); isB && b.Name() == "append" && sameExpr(l, c.Args[0]) {
								ok[ast.Unparen(c.Args[0])] = true
							}
						}
					}
				}
			}
		case *ast.RangeStmt:
			ok[ast.Unparen(n.X)] = true
		case *ast.BinaryExpr:
			if isNil(t.info, n.X) {
				ok[ast.Unparen(n.Y)] = true
			}
			if isNil(t.info, n.Y) {
				ok[ast.Unparen(n.X)] = true
			}
		}
		return true
	})
	ast.Inspect(body, func(n ast.Node) bool {
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		id, isID := n.(*ast.Ident)
		if !isID || t.stateIdent(id) == nil {
			return true
		}
		// The top of the path from the variable: v, v.f, v[i], v.f[k].g.
		var e ast.Expr = id
		for {
			p := parent[e]
			switch x := p.(type) {
			case *ast.ParenExpr:
				e = x
				continue
			case *ast.SelectorExpr:
				// A field, not a method: a method value of a struct with
				// a map would share the map with its receiver.
				if sel := t.info.Selections[x]; x.X == e && sel != nil && sel.Kind() == types.FieldVal {
					e = x
					continue
				}
			case *ast.IndexExpr:
				if x.X == e {
					e = x
					continue
				}
			}
			break
		}
		if t.throughHeap(e) || !sharesMemory(t.typeOf(e)) {
			return true
		}
		if !ok[ast.Unparen(e)] {
			t.unsupportedIn(e, "a slice or a map of a package-level variable that a function changes, used other than by an index, len, delete, a range, a comparison with nil or an append to itself (a copy would share its memory)", issuePkgState)
		}
		return true
	})
	// The value written to a slice or a map of a variable is new memory.
	ast.Inspect(body, func(n ast.Node) bool {
		as, isA := n.(*ast.AssignStmt)
		if !isA {
			return true
		}
		for i, l := range as.Lhs {
			if t.stateRoot(l) == nil || !sharesMemory(t.typeOf(l)) {
				continue
			}
			if len(as.Lhs) != len(as.Rhs) || !t.freshDeep(as.Rhs[i], l) {
				t.unsupportedIn(l, "a slice or a map that is not new, written to a package-level variable that a function changes (it would share memory with the variable)", issuePkgState)
			}
		}
		return true
	})
}

// readOnlyLibCall tells if c calls a function of the standard library that
// writes no argument and whose results hold no slice, map or pointer: an
// argument of it is only read.
func (t *translator) readOnlyLibCall(c *ast.CallExpr) bool {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || !isStdPath(fn.Pkg().Path()) || len(t.inoutArgs(c)) > 0 {
		return false
	}
	if _, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr); !isSel {
		return false
	}
	if sel := t.info.Selections[ast.Unparen(c.Fun).(*ast.SelectorExpr)]; sel != nil {
		return false // a method: its receiver can keep the argument
	}
	res := fn.Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		if sharesMemory(res.At(i).Type()) || !t.stateEligible(res.At(i).Type()) {
			return false
		}
	}
	return true
}

// freshDeep tells if a value is new memory, with the slices and maps in it:
// nil, make, an append to the same place, or a composite literal whose
// values are new memory or hold none.
func (t *translator) freshDeep(e, place ast.Expr) bool {
	if t.freshContainer(e, place) {
		lit, isLit := ast.Unparen(e).(*ast.CompositeLit)
		if !isLit {
			return true
		}
		for _, el := range lit.Elts {
			v := el
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				v = kv.Value
			}
			if sharesMemory(t.typeOf(v)) && !t.freshDeep(v, nil) {
				return false
			}
		}
		return true
	}
	return !sharesMemory(t.typeOf(e))
}

// checkStateOrder rejects an expression that reads a variable and calls a
// function that writes it: Go does not fix the order of the two (the
// specification leaves the order of a read of a variable and a call open),
// and the model would fix one. A read in the arguments of the call itself
// comes before it, and an assignment to the whole variable comes after the
// value; a target such as m[k] reads m first, so a value that changes m is
// an error too.
func (t *translator) checkStateOrder(body ast.Node) {
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if _, isLit := n.(*ast.FuncLit); isLit {
			return false
		}
		stack = append(stack, n)
		c, isCall := n.(*ast.CallExpr)
		if !isCall {
			return true
		}
		callee := t.calledFunc(c)
		if callee == nil {
			return true
		}
		eff := t.heapEff[callee.Origin()]
		if eff == nil || len(eff.vars) == 0 {
			return true
		}
		var stmt ast.Stmt
		for i := len(stack) - 1; i >= 0; i-- {
			if s, ok := stack[i].(ast.Stmt); ok {
				stmt = s
				break
			}
		}
		if stmt == nil {
			return true
		}
		bare := map[ast.Expr]bool{}
		if as, ok := stmt.(*ast.AssignStmt); ok && (as.Tok == token.ASSIGN || as.Tok == token.DEFINE) {
			for _, l := range as.Lhs {
				if id, ok := ast.Unparen(l).(*ast.Ident); ok {
					bare[id] = true
				}
			}
		}
		found := ""
		ast.Inspect(stmt, func(m ast.Node) bool {
			if found != "" || m == nil {
				return false
			}
			if m == ast.Node(c) {
				return false
			}
			if s, ok := m.(ast.Stmt); ok && s != stmt {
				return false
			}
			if _, isLit := m.(*ast.FuncLit); isLit {
				return false
			}
			if id, ok := m.(*ast.Ident); ok && !bare[id] {
				if v := t.stateIdent(id); v != nil && eff.vars[v] {
					found = id.Name
				}
			}
			return true
		})
		if found != "" {
			t.unsupportedIn(c, fmt.Sprintf("a call of %s, which changes the package-level variable %s, in a statement that reads %s (Go does not fix the order of the read and the call: read it in a statement of its own)", callee.Name(), found, found), issuePkgState)
		}
		return true
	})
}

// syncNode tells if a node of a function body can make a write of another
// goroutine visible, or starts one: a call of sync or sync/atomic, a
// channel operation, a select, a go statement.
func (t *translator) syncNode(n ast.Node) bool {
	switch n := n.(type) {
	case *ast.GoStmt, *ast.SelectStmt, *ast.SendStmt:
		return true
	case *ast.UnaryExpr:
		return n.Op == token.ARROW
	case *ast.RangeStmt:
		_, isChan := t.typeOf(n.X).Underlying().(*types.Chan)
		return isChan
	case *ast.CallExpr:
		if fn := t.callee(n); fn != nil && fn.Pkg() != nil {
			switch fn.Pkg().Path() {
			case "sync", "sync/atomic":
				return true
			}
		}
	}
	return false
}

// checkStateSync rejects a function that uses the variables that change and
// can see a write of another goroutine: it locks a mutex, uses an atomic or
// a channel, or starts a goroutine, itself or in a function of the package
// that it calls (a least fixed point, as findHeap).
func (t *translator) checkStateSync(funcs []*ast.FuncDecl) {
	syncAt := map[*types.Func]ast.Node{}
	uses := map[*types.Func]bool{}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if fd.Body == nil {
				continue
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if _, ok := syncAt[fn]; !ok && t.syncNode(n) {
					syncAt[fn] = n
					changed = true
				}
				if id, ok := n.(*ast.Ident); ok && !uses[fn] && t.stateIdent(id) != nil {
					uses[fn] = true
					changed = true
				}
				if c, ok := n.(*ast.CallExpr); ok {
					if callee := t.calledFunc(c); callee != nil {
						if _, ok := syncAt[fn]; !ok {
							localSync := syncAt[callee.Origin()] != nil
							importedSync := t.isDep(callee.Pkg()) && t.depModelOf(callee.Origin()).sync[funcKey(callee.Origin())]
							if localSync || importedSync {
								syncAt[fn] = c
								changed = true
							}
						}
						if !uses[fn] && (uses[callee.Origin()] || t.depHeap(callee) != nil) {
							uses[fn] = true
							changed = true
						}
					}
				}
				return true
			})
		}
	}
	t.syncFuncs = syncAt
	var fns []*ast.FuncDecl
	for _, fd := range funcs {
		if fn := t.funcObj(fd); uses[fn] && syncAt[fn] != nil {
			fns = append(fns, fd)
		}
	}
	sort.Slice(fns, func(i, j int) bool { return fns[i].Pos() < fns[j].Pos() })
	for _, fd := range fns {
		t.unsupportedIn(syncAt[t.funcObj(fd)], "a function that uses a package-level variable that a function changes, and locks a mutex, uses an atomic or a channel, or starts a goroutine, itself or in a function that it calls (another goroutine can change the variable; see docs/trust.md)", issuePkgState)
	}
}
