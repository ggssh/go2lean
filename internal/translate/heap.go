package translate

// The heap for the struct types that the programmer marks with //lean:heap
// (issue #90, docs/design/shared-memory.md section 4, PLAN.md 8.65).
//
// A pointer *T to a marked type T is an address, Option (Ref T) in Lean
// (lean/Go2Lean/Heap.lean). The values of T live in a store, one for each
// marked type, in the structure Mem of the package. A function that reads
// or writes a marked type through a pointer, makes a new one, or calls a
// function that does, runs in HeapM Mem (findHeap). Mem also holds the
// world of the inputs, so a function in HeapM can call a function in GoIO
// (the lift of Heap.lean), and a function that reads an input and the heap
// runs in HeapM Mem.
//
// An address is a plain value: a copy of it is a copy of the address, as in
// Go, so the rules of shared memory of the value model do not apply to it
// (mayShare is false for it). The memory that it points to is in the heap,
// and a write through it is a write of the heap, not of the variable.
//
// What is not supported is an error with a clear reason (heapNeeds): a
// value of a marked type (not a pointer), a field of a marked type that
// would share memory with the value model (a pointer to a type that is not
// marked, an interface, a function), a slice or a map of a node in a place
// other than an index, len or delete (it would share the memory of the
// node), a use of the heap in a function literal or as a function value,
// and the contracts that read the heap (#90, step 2).

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"strings"
	"sync"
)

// heapMarked has each struct type that a //lean:heap comment marks, as a
// *types.TypeName. Type names are unique for each type check, so one map
// serves all the translations of a run.
var heapMarked sync.Map

// heapIssue is the issue of the heap.
const heapIssue = 90

// markHeapTypes records the types of the package with //lean:heap in their
// doc comment.
func (t *translator) markHeapTypes() {
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.TYPE {
				continue
			}
			for _, s := range g.Specs {
				ts := s.(*ast.TypeSpec)
				doc := ts.Doc
				if doc == nil && len(g.Specs) == 1 {
					doc = g.Doc
				}
				for _, dir := range t.directives(doc) {
					if dir.kind != "heap" {
						continue
					}
					if obj, ok := t.info.Defs[ts.Name].(*types.TypeName); ok {
						heapMarked.Store(obj, true)
					}
				}
			}
		}
	}
}

// heapNamed gives the type if it is a struct type marked //lean:heap.
func heapNamed(ty types.Type) *types.Named {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok {
		return nil
	}
	if _, ok := heapMarked.Load(n.Obj()); !ok {
		return nil
	}
	return n
}

// heapPtrElem gives T if ty is *T with T marked //lean:heap.
func heapPtrElem(ty types.Type) *types.Named {
	if ty == nil {
		return nil
	}
	p, ok := types.Unalias(ty).(*types.Pointer)
	if !ok {
		return nil
	}
	return heapNamed(p.Elem())
}

// isHeapPtr tells if ty is a pointer to a marked type: an address.
func isHeapPtr(ty types.Type) bool { return heapPtrElem(ty) != nil }

// isHeapPtrExpr tells if e has the type of a pointer to a marked type.
func (t *translator) isHeapPtrExpr(e ast.Expr) bool {
	return isHeapPtr(t.typeOf(e))
}

// heapNeeds records an error for a use of the heap that the translator does
// not support.
func (t *translator) heapNeeds(at ast.Node, what string) string {
	return t.unsupportedIn(at, what, heapIssue)
}

// heapTypes gives the marked types of the package, in the order of the
// model.
func heapTypes(structs []*types.TypeName) []*types.TypeName {
	var out []*types.TypeName
	for _, s := range structs {
		if heapNamed(s.Type()) != nil {
			out = append(out, s)
		}
	}
	return out
}

// checkHeapType checks a marked type: a struct with no type parameters,
// whose fields are values of the value model with no memory to share, or
// pointers to marked types, or slices, maps and arrays of these.
func (t *translator) checkHeapType(s *ast.TypeSpec) {
	obj := t.info.Defs[s.Name].(*types.TypeName)
	st, ok := obj.Type().Underlying().(*types.Struct)
	if !ok {
		t.heapNeeds(s, "//lean:heap on a type that is not a struct")
		return
	}
	if s.TypeParams != nil {
		t.heapNeeds(s, "//lean:heap on a generic type")
		return
	}
	if zeroSized(obj.Type()) {
		// Go may give two zero-sized variables the same address, and
		// comparing the pointers is unspecified. The heap gives each node a
		// distinct address, so a contract could prove a result that Go
		// does not give (issue #450).
		t.heapNeeds(s, fmt.Sprintf("the //lean:heap type %s has size zero (no fields, or only fields of size zero, or an array of length zero): Go may give two allocations of it the same address, so a comparison of two pointers to it is unspecified, and the model has distinct addresses; add a field, or do not use a pointer to it (issue #450)", s.Name.Name))
		return
	}
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Embedded() {
			continue // structDecl gives the error
		}
		if why := heapFieldWhy(f.Type(), true); why != "" {
			t.heapNeeds(s, fmt.Sprintf("the field %s of the //lean:heap type %s: %s", f.Name(), s.Name.Name, why))
			continue
		}
		if !isHeapPtr(f.Type()) && heapPointsTo(f.Type(), obj) {
			// Slice (Option (Ref T)) in the structure T is a nested
			// inductive type that Lean rejects.
			t.heapNeeds(s, fmt.Sprintf("the field %s of the //lean:heap type %s: a slice, a map or a struct that holds a pointer to %s itself (Lean cannot nest the structure in itself; a field *%s can)", f.Name(), s.Name.Name, s.Name.Name, s.Name.Name))
		}
	}
	// Two marked types that point to each other: Lean needs each structure
	// before the structures that name it.
	for _, other := range heapReach(obj.Type(), map[types.Type]bool{}) {
		if other != obj && heapPointsTo(other.Type(), obj) {
			t.heapNeeds(s, fmt.Sprintf("the //lean:heap types %s and %s point to each other (a cycle of two types; a type can point to itself)", obj.Name(), other.Name()))
			return
		}
	}
}

// zeroSized tells if a value of type ty has size zero in Go: a struct with
// no fields or with only fields of size zero, or an array of length zero or
// of elements of size zero.
func zeroSized(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !zeroSized(u.Field(i).Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return u.Len() == 0 || zeroSized(u.Elem())
	}
	return false
}

// heapFieldWhy says why a value of type ty cannot be in a node of the heap,
// or gives "". top is true for the type of the field itself: a slice or a
// map can be a field, but not an element of one (it would share memory).
func heapFieldWhy(ty types.Type, top bool) string {
	if isHeapPtr(ty) {
		return ""
	}
	if heapNamed(ty) != nil {
		return "a value of a //lean:heap type (use a pointer)"
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil {
		switch n.Obj().Pkg().Path() {
		case "sync", "sync/atomic", "time", "os", "io", "bytes", "strings":
			return "a type of the package " + n.Obj().Pkg().Path()
		}
	}
	if isError(ty) {
		return "an error"
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return ""
	case *types.Pointer:
		return "a pointer to a type that is not //lean:heap (it would share memory with the value model)"
	case *types.Slice:
		if !top {
			return "a slice in a slice, a map or a struct (shared memory)"
		}
		return heapFieldWhy(u.Elem(), false)
	case *types.Map:
		if !top {
			return "a map in a slice, a map or a struct (shared memory)"
		}
		if why := heapFieldWhy(u.Key(), false); why != "" {
			return why
		}
		return heapFieldWhy(u.Elem(), false)
	case *types.Array:
		return heapFieldWhy(u.Elem(), false)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if why := heapFieldWhy(u.Field(i).Type(), false); why != "" {
				return why
			}
		}
		return ""
	case *types.Signature:
		return "a function value"
	case *types.Interface:
		return "an interface"
	case *types.Chan:
		return "a channel"
	}
	return "the type " + ty.String()
}

// heapReach gives the marked types that a value of type ty points to, through
// its fields and elements.
func heapReach(ty types.Type, seen map[types.Type]bool) []*types.TypeName {
	if seen[ty] {
		return nil
	}
	seen[ty] = true
	if n := heapPtrElem(ty); n != nil {
		out := []*types.TypeName{n.Obj()}
		return append(out, heapReach(n.Underlying(), seen)...)
	}
	var out []*types.TypeName
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		out = heapReach(u.Elem(), seen)
	case *types.Array:
		out = heapReach(u.Elem(), seen)
	case *types.Map:
		out = append(heapReach(u.Key(), seen), heapReach(u.Elem(), seen)...)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			out = append(out, heapReach(u.Field(i).Type(), seen)...)
		}
	}
	return out
}

// heapPointsTo tells if a value of type ty points to the marked type obj.
func heapPointsTo(ty types.Type, obj *types.TypeName) bool {
	for _, o := range heapReach(ty, map[types.Type]bool{}) {
		if o == obj {
			return true
		}
	}
	return false
}

// memName is the Lean name of the heap of the package. A type of the
// package with the name Mem gets a prime.
func (t *translator) memName() string {
	if t.pkg.Scope().Lookup("Mem") != nil {
		return "Mem'"
	}
	return "Mem"
}

// storeField is the field of Mem with the store of a marked type.
func storeField(tn *types.TypeName) string {
	return "heap" + tn.Name()
}

// memDecl gives the heap of the package: a structure with the world of the
// inputs, one store for each marked type, and one field for each
// package-level variable that a function changes (issue #134), whose default
// is its value after the init functions, and the instances of HasWorld and
// HasStore with their simp lemmas.
func (t *translator) memDecl(heaps []*types.TypeName, vars []types.Object) string {
	mem := t.memName()
	var b strings.Builder
	b.WriteString("\n/-- The state of the package (issues #90, #134): the world of the inputs,\none store for each type marked `//lean:heap`, and the package-level\nvariables that a function changes, with their values after the init\nfunctions. -/\n")
	fmt.Fprintf(&b, "structure %s where\n", mem)
	b.WriteString("  world : World := {}\n")
	own := map[packageSlot]string{}
	path := t.opts.PkgPath
	for _, tn := range heaps {
		fld := storeField(tn)
		own[packageSlot{path, fld}] = fld
		fmt.Fprintf(&b, "  %s : Store %s := default\n", fld, t.typeRef(tn.Name()))
	}
	for _, o := range vars {
		// stateInit has the type and the initial value: "T := v".
		fld := t.stateVars[o]
		own[packageSlot{path, fld}] = fld
		fmt.Fprintf(&b, "  %s : %s\n", fld, t.stateInit[o])
	}
	t.packageFields(&b, own)
	b.WriteString("  deriving Inhabited\n\n")
	fmt.Fprintf(&b, "instance : HasWorld %s := ⟨%s.world, fun h w => { h with world := w }, fun _ _ => rfl⟩\n", mem, mem)
	fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.world_eq (h : %s) : HasWorld.world h = h.world := rfl\n", mem, mem)
	fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.setWorld_eq (h : %s) (w : World) :\n    HasWorld.setWorld h w = { h with world := w } := rfl\n", mem, mem)
	for _, tn := range heaps {
		n, fld := t.typeRef(tn.Name()), storeField(tn)
		fmt.Fprintf(&b, "\ninstance : HasStore %s %s := ⟨%s.%s, fun h s => { h with %s := s }, fun _ _ => rfl⟩\n", mem, n, mem, fld, fld)
		fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.store_%s (h : %s) : HasStore.store (α := %s) h = h.%s := rfl\n", mem, tn.Name(), mem, n, fld)
		fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.setStore_%s (h : %s) (s : Store %s) :\n    HasStore.setStore h s = { h with %s := s } := rfl\n", mem, tn.Name(), mem, n, fld)
	}
	t.packageProjections(&b)
	return b.String()
}

// heapDirect tells if a node of a function body reads, writes or makes a
// value of a marked type: p.f or *p with p a pointer to one, &T{…} or
// new(T); or reads or writes a package-level variable that changes.
func (t *translator) heapDirect(n ast.Node) bool {
	switch n := n.(type) {
	case *ast.Ident:
		// A package-level variable that a function changes is a field of
		// the state (issue #134).
		return t.stateIdent(n) != nil
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[n]; ok && sel.Kind() == types.FieldVal {
			return t.isHeapPtrExpr(n.X)
		}
	case *ast.StarExpr:
		return t.isHeapPtrExpr(n.X)
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			if lit, ok := ast.Unparen(n.X).(*ast.CompositeLit); ok {
				return heapNamed(t.info.Types[lit].Type) != nil
			}
		}
	case *ast.CallExpr:
		if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) == 1 {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "new" {
				return heapNamed(t.info.Types[n.Args[0]].Type) != nil
			}
		}
	}
	return false
}

// findHeap finds the functions that run in HeapM: those that use the heap
// directly, and those that call one of them (a least fixed point, as
// findInputs).
func (t *translator) findHeap(funcs []*ast.FuncDecl) {
	t.heapFuncs = map[*types.Func]bool{}
	if t.opts.Imported || t.hasTrusted() {
		t.findStateUses()
	} else {
		t.stateUses = map[*types.Func]*stateUse{}
	}
	t.findInputs(funcs, t.unseenInputs(funcs))
	for _, fd := range funcs {
		if u := t.trustedState(fd); u != nil && u.uses {
			t.heapFuncs[t.funcObj(fd)] = true // also by a call that the loop below misses
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if t.heapFuncs[fn] || fd.Body == nil {
				continue
			}
			found := false
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if found {
					return false
				}
				if _, ok := n.(*ast.FuncLit); ok {
					return false // checkHeapUses rejects it
				}
				if t.heapDirect(n) {
					found = true
				}
				if c, ok := n.(*ast.CallExpr); ok {
					if callee := t.calledFunc(c); callee != nil && t.usesHeap(callee) {
						found = true
					}
				}
				return !found
			})
			if found {
				t.heapFuncs[fn] = true
				changed = true
			}
		}
	}
}

// A map compares keys using Go equality, including fields and array
// elements. Only heap pointers retain their address in the model (#336).
func (t *translator) keyNeedsPointerIdentity(ty types.Type) bool {
	ty = t.substType(ty)
	if _, ok := types.Unalias(ty).(*types.TypeParam); ok {
		// A comparable type parameter can be instantiated with a pointer.
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return !isHeapPtr(ty)
	case *types.Array:
		return u.Len() != 0 && t.keyNeedsPointerIdentity(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if t.keyNeedsPointerIdentity(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// checkHeapUses rejects the uses of the heap that the model does not have:
// in a function literal (it is in GoM), a function of the heap as a value,
// and a slice or a map of a node in a place other than an index, len,
// delete, or the target of an append to itself.
func (t *translator) checkHeapUses(fd *ast.FuncDecl) {
	calls := map[ast.Expr]bool{}
	// Inspect the signature too. A map may enter through a parameter,
	// without a map literal or make in the body.
	reportedKey := false
	ast.Inspect(fd, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !reportedKey {
			ty := t.typeOf(e)
			if isMap(ty) && t.keyNeedsPointerIdentity(ty.Underlying().(*types.Map).Key()) {
				t.unsupportedShared(e, "a map key that may require pointer identity (the value model stores only the pointed-to value)", RuleHeap)
				reportedKey = true
			}
		}
		if c, ok := n.(*ast.CallExpr); ok {
			calls[ast.Unparen(c.Fun)] = true
			switch x := ast.Unparen(c.Fun).(type) { // F[int](v)
			case *ast.IndexExpr:
				calls[ast.Unparen(x.X)] = true
			case *ast.IndexListExpr:
				calls[ast.Unparen(x.X)] = true
			}
			if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
				calls[sel.Sel] = true
			}
		}
		return true
	})
	var walk func(n ast.Node, inLit bool)
	walk = func(n ast.Node, inLit bool) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				if n != nil && !inLit {
					walk(n.Body, true)
					return false
				}
			case *ast.Ident:
				if fn, ok := t.info.Uses[n].(*types.Func); ok && t.usesHeap(fn) && !calls[n] {
					t.heapNeeds(n, "a function that uses the heap as a function value")
				}
			case *ast.SelectorExpr:
				if sel, ok := t.info.Selections[n]; ok && sel.Kind() == types.MethodVal && !calls[n] {
					if fn, ok := sel.Obj().(*types.Func); ok && t.usesHeap(fn) {
						t.heapNeeds(n, "a method that uses the heap as a function value")
					}
				}
			}
			if inLit {
				if id, ok := n.(*ast.Ident); ok && t.stateIdent(id) != nil {
					t.unsupportedIn(n, "a package-level variable that a function changes, in a function literal (the literal does not run in the state of the package)", issuePkgState)
					return false
				}
				if t.heapDirect(n) {
					t.heapNeeds(n, "a read or a write of the heap in a function literal")
					return false
				}
				if c, ok := n.(*ast.CallExpr); ok {
					if callee := t.calledFunc(c); callee != nil && t.usesHeap(callee) {
						t.heapNeeds(c, "a call of a function that uses the heap in a function literal")
						return false
					}
				}
			}
			return true
		})
	}
	walk(fd.Body, false)
	t.checkNodeContainers(fd.Body)
}

// nodeContainer tells if e is a slice or a map in a node of the heap: a
// field of a marked type, through a pointer.
func (t *translator) nodeContainer(e ast.Expr) bool {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok || !t.isHeapPtrExpr(sel.X) {
		return false
	}
	switch t.typeOf(sel).Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return false
}

// checkNodeContainers rejects a slice or a map of a node that is used other
// than by an index (a read or a write of an element), len, cap, delete, a
// range, or `p.s = append(p.s, …)`. A copy of it would share the memory of
// the node, and the model would copy it.
func (t *translator) checkNodeContainers(body ast.Node) {
	ok := map[ast.Expr]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IndexExpr:
			ok[ast.Unparen(n.X)] = true
		case *ast.CallExpr:
			if id, isID := ast.Unparen(n.Fun).(*ast.Ident); isID {
				if b, isB := t.info.Uses[id].(*types.Builtin); isB && len(n.Args) > 0 {
					switch b.Name() {
					case "len", "cap", "delete":
						ok[ast.Unparen(n.Args[0])] = true
					}
				}
			}
		case *ast.AssignStmt:
			// p.s = append(p.s, v): the node gets the new slice; nothing
			// else has the old one.
			if len(n.Lhs) == 1 && len(n.Rhs) == 1 {
				if c, isC := ast.Unparen(n.Rhs[0]).(*ast.CallExpr); isC && len(c.Args) > 0 && !c.Ellipsis.IsValid() {
					if id, isID := ast.Unparen(c.Fun).(*ast.Ident); isID {
						if b, isB := t.info.Uses[id].(*types.Builtin); isB && b.Name() == "append" && sameExpr(n.Lhs[0], c.Args[0]) {
							ok[ast.Unparen(c.Args[0])] = true
						}
					}
				}
			}
			for _, l := range n.Lhs {
				// A new value of the slice or the map of a node.
				ok[ast.Unparen(l)] = true
			}
		case *ast.RangeStmt:
			ok[ast.Unparen(n.X)] = true
		case *ast.BinaryExpr:
			// m == nil and s == nil compare, and copy nothing.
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
		e, isE := n.(ast.Expr)
		if !isE || !t.nodeContainer(e) {
			return true
		}
		if !ok[ast.Unparen(e)] {
			t.heapNeeds(e, "a slice or a map of a //lean:heap node used other than by an index, len, delete, a range, a comparison with nil or an append to itself (a copy would share the memory of the node)")
		}
		return true
	})
	// The value written to a slice or a map of a node is new memory.
	ast.Inspect(body, func(n ast.Node) bool {
		as, isA := n.(*ast.AssignStmt)
		if !isA || len(as.Lhs) != len(as.Rhs) {
			return true
		}
		for i, l := range as.Lhs {
			if t.nodeContainer(l) && !t.freshContainer(as.Rhs[i], l) {
				t.heapNeeds(as.Rhs[i], "a slice or a map that is not new, written to a //lean:heap node (it would share memory with the node)")
			}
		}
		return true
	})
}

// freshContainer tells if the value of a slice or a map is new memory: a
// composite literal, make, nil, or an append to the same place.
func (t *translator) freshContainer(e, place ast.Expr) bool {
	e = ast.Unparen(e)
	if isNil(t.info, e) {
		return true
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				switch b.Name() {
				case "make":
					return true
				case "append":
					return place != nil && len(x.Args) > 0 && sameExpr(x.Args[0], place)
				}
			}
		}
	}
	return false
}

// sameExpr tells if two expressions are the same text: a variable and its
// fields.
func sameExpr(a, b ast.Expr) bool {
	switch x := ast.Unparen(a).(type) {
	case *ast.Ident:
		y, ok := ast.Unparen(b).(*ast.Ident)
		return ok && x.Name == y.Name
	case *ast.SelectorExpr:
		y, ok := ast.Unparen(b).(*ast.SelectorExpr)
		return ok && x.Sel.Name == y.Sel.Name && sameExpr(x.X, y.X)
	}
	return false
}

// checkHeapLit checks a field value of a composite literal of a marked
// type: a slice or a map must be new memory.
func (t *translator) checkHeapLit(lit *ast.CompositeLit) {
	for _, el := range lit.Elts {
		v := el
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			v = kv.Value
		}
		switch t.typeOf(v).Underlying().(type) {
		case *types.Slice, *types.Map:
			if !t.freshContainer(v, nil) {
				t.heapNeeds(v, "a slice or a map that is not new, in a //lean:heap node (it would share memory with the node)")
			}
		}
	}
}

// heapLoad reads the node at the pointer p: Heap.load, which panics if p
// is nil. In a loop invariant, it is the node in the heap _h of the
// invariant, or the zero value for nil.
func (f *funcCtx) heapLoad(p string) string {
	if f.pure {
		return "(Heap.at! _h " + atom(p) + ")"
	}
	return "(← Heap.load " + atom(p) + ")"
}

// heapNew translates &T{…} and new(T) of a marked type: Heap.new.
func (f *funcCtx) heapNew(lit *ast.CompositeLit, ty types.Type, at ast.Node) string {
	t := f.t
	if f.fd == nil {
		return t.heapNeeds(at, "a new //lean:heap node in the value of a package-level variable (the heap is a state of the functions, as the variables that change will be: issue #134)")
	}
	if f.pure {
		return t.heapNeeds(at, "a new //lean:heap node in a loop condition")
	}
	t.heapValue++
	defer func() { t.heapValue-- }()
	v := "({} : " + t.leanType(ty, at) + ")"
	if lit != nil {
		t.checkHeapLit(lit)
		v = f.compositeLit(lit)
	}
	return "(← Heap.new " + atom(v) + ")"
}

// heapTarget splits an assignment target in the heap into the pointer to
// the node and the steps in the node: for n.prev.next, the pointer n.prev
// and the step .next; for c.items[k], the pointer c and the steps .items
// and [k]. It gives nil if the target is not in the heap.
func (f *funcCtx) heapTarget(l ast.Expr) (ptr ast.Expr, rest []ast.Expr) {
	t := f.t
	e := ast.Unparen(l)
	for {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if t.isHeapPtrExpr(x.X) {
				return x.X, append([]ast.Expr{x}, rest...)
			}
			rest = append([]ast.Expr{x}, rest...)
			e = ast.Unparen(x.X)
		case *ast.IndexExpr:
			rest = append([]ast.Expr{x}, rest...)
			e = ast.Unparen(x.X)
		case *ast.StarExpr:
			if t.isHeapPtrExpr(x.X) {
				return x.X, append([]ast.Expr{x}, rest...)
			}
			return nil, nil
		default:
			return nil, nil
		}
	}
}

// heapAssign writes value to a target in the heap: Heap.modify on the node,
// with the change of the value model in it (update). It gives false if the
// target is not in the heap.
func (f *funcCtx) heapAssign(l ast.Expr, value string, ind int) bool {
	t := f.t
	ptr, rest := f.heapTarget(l)
	if ptr == nil {
		return false
	}
	// The pointer first: Go evaluates the operands of the target before it
	// assigns, and a call in the value can change the heap.
	p := f.value(ptr)
	if strings.Contains(p, "(←") {
		tn := f.tmp("p")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(p)))
		p = tn
	}
	var steps []step
	for _, e := range rest {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if t.isPointer(x.X) && !t.isHeapPtrExpr(x.X) {
				t.heapNeeds(x, "a write through a pointer that is not //lean:heap in a //lean:heap node")
				return true
			}
			steps = append(steps, step{kind: 'f', name: leanField(x.Sel.Name)})
		case *ast.StarExpr:
			// *p = v: the whole node.
		case *ast.IndexExpr:
			i := f.value(x.Index)
			if strings.Contains(i, "(←") {
				tn := f.tmp("i")
				f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(i)))
				i = tn
			}
			kind := byte('i')
			if isMap(t.typeOf(x.X)) {
				kind = 'm'
			}
			steps = append(steps, step{kind: kind, index: atom(i)})
		}
	}
	if strings.Contains(value, "(←") {
		tn := f.tmp("v")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(value)))
		value = tn
	}
	if t.opts.Defect == "heap-drop-write" {
		// Only for the test that the differential test finds a write that
		// the model loses.
		f.line(ind, "pure ()")
		return true
	}
	if len(steps) == 0 {
		f.line(ind, fmt.Sprintf("Heap.store %s %s", atom(p), atom(strip(value))))
		return true
	}
	f.line(ind, fmt.Sprintf("Heap.modify %s (fun s0 => %s)", atom(p), update("s0", steps, value, 1)))
	return true
}

// checkHeapAssign rejects the assignments to the heap whose order of
// evaluation the model would change: two or more targets where one is in the
// heap (Go evaluates all the operands of the targets, and then assigns), and
// a target whose pointer reads the heap when the value calls a function
// that can change it.
func (f *funcCtx) checkHeapAssign(s *ast.AssignStmt) bool {
	t := f.t
	inHeap := 0
	for _, l := range s.Lhs {
		if ptr, _ := f.heapTarget(l); ptr != nil {
			inHeap++
			if _, isID := ast.Unparen(ptr).(*ast.Ident); !isID && t.callsHeap(s.Rhs) {
				t.heapNeeds(s, "an assignment to the heap through a pointer that is read from the heap, with a value that calls a function that uses the heap (Go reads the pointer first: write it to a variable)")
				return false
			}
		}
	}
	if inHeap > 0 && len(s.Lhs) > 1 {
		t.heapNeeds(s, "an assignment of two or more values where a target is in the heap (write one assignment for each)")
		return false
	}
	return true
}

// callsHeap tells if one of the expressions calls a function that uses the
// heap.
func (t *translator) callsHeap(es []ast.Expr) bool {
	found := false
	for _, e := range es {
		ast.Inspect(e, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				if callee := t.calledFunc(c); callee != nil && t.usesHeap(callee) {
					found = true
				}
			}
			return !found
		})
	}
	return found
}

// heapMeasure gives the measure of a loop that walks a list of nodes, for
// `//lean:decreases length(p)` in a function in HeapM: the number of nodes
// from p along the field that the loop steps by (p = p.next), in the heap
// _h at each iteration (Store.length).
func (f *funcCtx) heapMeasure(obj types.Object, tn *types.Named, at ast.Node) (string, bool) {
	t := f.t
	n, ok := f.names[obj]
	if !ok || f.curLoop == nil {
		return "", false
	}
	field := ""
	ast.Inspect(f.curLoop, func(nd ast.Node) bool {
		as, ok := nd.(*ast.AssignStmt)
		if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return true
		}
		if l, ok := ast.Unparen(as.Lhs[0]).(*ast.Ident); ok && t.info.Uses[l] == obj {
			if sel, ok := ast.Unparen(as.Rhs[0]).(*ast.SelectorExpr); ok {
				if x, ok := ast.Unparen(sel.X).(*ast.Ident); ok && t.info.Uses[x] == obj {
					field = sel.Sel.Name
				}
			}
		}
		return true
	})
	if field == "" {
		return "", false
	}
	return fmt.Sprintf("((_h.%s.length %s.%s %s : Nat) : Int)", storeField(tn.Obj()), t.typeRef(tn.Obj().Name()), leanField(field), n), true
}

// throughHeap tells if a place is in the heap: its path reads a node
// through a pointer to a marked type (p.f, c.items[k], *p).
func (t *translator) throughHeap(l ast.Expr) bool {
	e := l
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if t.isHeapPtrExpr(x.X) {
				return true
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			if t.isHeapPtrExpr(x.X) {
				return true
			}
			e = x.X
		default:
			return false
		}
	}
}

// checkHeapSystem rejects the heap in the functions of a concurrent program
// (//lean:system): their state machine has no heap, and the heap is of one
// goroutine.
func (t *translator) checkHeapSystem(funcs []*ast.FuncDecl, members map[*ast.FuncDecl]bool) {
	for _, fd := range funcs {
		if !members[fd] || fd.Body == nil {
			continue
		}
		found := false
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if found {
				return false
			}
			switch n := n.(type) {
			case ast.Expr:
				if tv, ok := t.info.Types[n]; ok && tv.Type != nil && (isHeapPtr(tv.Type) || heapNamed(tv.Type) != nil) {
					t.heapNeeds(n, "the heap in a concurrent program (//lean:system)")
					found = true
					return false
				}
				if id, ok := n.(*ast.Ident); ok {
					if t.stateIdent(id) != nil {
						t.unsupportedIn(n, "a package-level variable that a function changes, in a concurrent program (//lean:system)", issuePkgState)
						found = true
						return false
					}
					if fn, ok := t.info.Uses[id].(*types.Func); ok && t.usesHeap(fn) {
						t.heapNeeds(n, "the heap in a concurrent program (//lean:system)")
						found = true
						return false
					}
				}
			}
			return true
		})
	}
}

// heapEffect is what a function or a loop can change in the heap (issue
// #90, the default frame): the fields of each marked type that it writes
// ("*" for a write of the whole node, *p = v), and the marked types of which
// it makes new nodes. A store that it neither writes nor allocates is the
// same after it, and the contract says so without the programmer
// (frameText). The proof checks it: an effect that this analysis misses
// makes a contract that go_verify cannot prove, not a false theorem. A
// trusted function has no proof, so stateUses has its effect.
type heapEffect struct {
	writes map[*types.TypeName]map[string]bool
	allocs map[*types.TypeName]bool
	// vars are the package-level variables that it writes (issue #134).
	vars map[types.Object]bool
	// imports records a call that uses an imported package view.
	imports bool
}

func newHeapEffect() *heapEffect {
	return &heapEffect{writes: map[*types.TypeName]map[string]bool{}, allocs: map[*types.TypeName]bool{}, vars: map[types.Object]bool{}}
}

// add adds the effect o to e, and tells if e changed.
func (e *heapEffect) add(o *heapEffect) bool {
	changed := o.imports && !e.imports
	e.imports = e.imports || o.imports
	for tn, fs := range o.writes {
		for f := range fs {
			changed = e.write(tn, f) || changed
		}
	}
	for tn := range o.allocs {
		if !e.allocs[tn] {
			e.allocs[tn] = true
			changed = true
		}
	}
	for v := range o.vars {
		if !e.vars[v] {
			e.vars[v] = true
			changed = true
		}
	}
	return changed
}

// write records a write of the field f of the type tn, and tells if it is
// new.
func (e *heapEffect) write(tn *types.TypeName, f string) bool {
	if e.writes[tn] == nil {
		e.writes[tn] = map[string]bool{}
	}
	if e.writes[tn][f] {
		return false
	}
	e.writes[tn][f] = true
	return true
}

// touches tells if the effect writes or allocates the store of tn.
func (e *heapEffect) touches(tn *types.TypeName) bool {
	return len(e.writes[tn]) > 0 || e.allocs[tn]
}

// heapWriteTarget gives the marked type and the field of a target in the
// heap: for n.prev.next, the type of n.prev and next; for c.items[k], the
// type of c and items; for *p, the type of p and "*".
func (t *translator) heapWriteTarget(l ast.Expr) (*types.TypeName, string) {
	e := ast.Unparen(l)
	for {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				return tn.Obj(), x.Sel.Name
			}
			e = ast.Unparen(x.X)
		case *ast.IndexExpr:
			e = ast.Unparen(x.X)
		case *ast.StarExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				return tn.Obj(), "*"
			}
			return nil, ""
		default:
			return nil, ""
		}
	}
}

// heapEffectOf gives the effect of a part of a function: its writes of the
// heap, its new nodes, and the effects of the functions that it calls
// (t.heapEff, as far as findHeapEffects knows them).
func (t *translator) heapEffectOf(n ast.Node) *heapEffect {
	return t.bodyEffect(n, false)
}

// bodyEffect is heapEffectOf, and with lits also for the code in the function
// literals.
func (t *translator) bodyEffect(n ast.Node, lits bool) *heapEffect {
	e := newHeapEffect()
	target := func(l ast.Expr) {
		if tn, f := t.heapWriteTarget(l); tn != nil {
			e.write(tn, f)
		}
		if v := t.stateRoot(l); v != nil {
			e.vars[v] = true
		}
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return lits // checkHeapUses rejects the heap in it
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				target(l)
			}
		case *ast.IncDecStmt:
			target(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				if n.Key != nil {
					target(n.Key)
				}
				if n.Value != nil {
					target(n.Value)
				}
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				if lit, ok := ast.Unparen(n.X).(*ast.CompositeLit); ok {
					if tn := heapNamed(t.info.Types[lit].Type); tn != nil {
						e.allocs[tn.Obj()] = true
					}
				}
			}
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "new":
						if len(n.Args) == 1 {
							if tn := heapNamed(t.info.Types[n.Args[0]].Type); tn != nil {
								e.allocs[tn.Obj()] = true
							}
						}
					case "delete", "clear":
						if len(n.Args) > 0 {
							target(n.Args[0])
						}
					}
				}
			}
			// The call writes a place of the heap that it gets the address of: set(&p.n),
			// p.c.hit() (issue #1031).
			for _, a := range t.inoutArgs(n) {
				if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND {
					a = u.X
				}
				target(a)
			}
			if callee := t.calledFunc(n); callee != nil {
				e.imports = e.imports || t.depHeap(callee) != nil
				if o := t.heapEff[callee.Origin()]; o != nil {
					e.add(o)
				}
			}
		}
		return true
	})
	return e
}

// findHeapEffects finds the effect of each function that uses the heap: a
// least fixed point over the calls, as findHeap.
func (t *translator) findHeapEffects(funcs []*ast.FuncDecl) {
	t.heapEff = map[*types.Func]*heapEffect{}
	for _, fd := range funcs {
		if fn := t.funcObj(fd); t.heapFuncs[fn] {
			t.heapEff[fn] = newHeapEffect()
			if u := t.trustedState(fd); u != nil {
				t.heapEff[fn].add(u.eff)
				t.heapEff[fn].imports = len(u.deps) > 0
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if t.heapEff[fn] == nil || fd.Body == nil {
				continue
			}
			if t.heapEff[fn].add(t.heapEffectOf(fd.Body)) {
				changed = true
			}
		}
	}
}

// frameText gives the default frame of a function of the heap, as the parts
// of its postcondition: now is the heap after the call and old the heap at
// the call. For each marked type:
//
//   - a store that the function neither writes nor allocates is the same;
//   - a store that it writes but does not allocate has the same addresses in
//     use (next), and the fields that it does not write are the same in each
//     node.
//
// The world of the inputs is the same if the function reads no input, and
// each package-level variable that changes and that the function does not
// write is the same (issue #134).
func (t *translator) frameText(eff *heapEffect, io bool, now, old string) []string {
	var out []string
	if !io {
		out = append(out, fmt.Sprintf("%s.world = %s.world", now, old))
	}
	for _, tn := range t.heapStores {
		fld := storeField(tn)
		if !eff.touches(tn) {
			out = append(out, fmt.Sprintf("%s.%s = %s.%s", now, fld, old, fld))
			continue
		}
		if eff.allocs[tn] {
			continue
		}
		out = append(out, fmt.Sprintf("%s.%s.next = %s.%s.next", now, fld, old, fld))
		if eff.writes[tn]["*"] {
			continue
		}
		st := tn.Type().Underlying().(*types.Struct)
		var same []string
		for i := 0; i < st.NumFields(); i++ {
			f := st.Field(i)
			if eff.writes[tn][f.Name()] {
				continue
			}
			same = append(same, fmt.Sprintf("(%s.%s.read r).%s = (%s.%s.read r).%s", now, fld, leanField(f.Name()), old, fld, leanField(f.Name())))
		}
		if len(same) > 0 {
			out = append(out, "(∀ r, "+strings.Join(same, " ∧ ")+")")
		}
	}
	for _, v := range t.stateFields() {
		if !eff.vars[v] {
			fld := t.stateVars[v]
			out = append(out, fmt.Sprintf("%s.%s = %s.%s", now, fld, old, fld))
		}
	}
	return out
}

// loopFrame gives the default frame of a loop in a function of the heap, as
// parts of its invariant: the stores that the loop neither writes nor
// allocates are the same as at the start of the loop (the heap entry, which
// the model gets before the loop), and so is the world if the function
// reads no input, and each package-level variable that the loop does not
// write. If nothing of the heap changes, it is _h = entry.
func (f *funcCtx) loopFrame(entry string, parts ...ast.Node) []string {
	t := f.t
	eff := newHeapEffect()
	for _, n := range parts {
		if n != nil && !reflect.ValueOf(n).IsNil() {
			eff.add(t.heapEffectOf(n))
		}
	}
	var out []string
	all := true
	if f.io {
		all = false
	} else {
		out = append(out, fmt.Sprintf("_h.world = %s.world", entry))
	}
	for _, tn := range t.heapStores {
		if eff.touches(tn) {
			all = false
			continue
		}
		out = append(out, fmt.Sprintf("_h.%s = %s.%s", storeField(tn), entry, storeField(tn)))
	}
	for _, v := range t.stateFields() {
		if eff.vars[v] {
			all = false
			continue
		}
		fld := t.stateVars[v]
		out = append(out, fmt.Sprintf("_h.%s = %s.%s", fld, entry, fld))
	}
	if all {
		return []string{"_h = " + entry}
	}
	return out
}
