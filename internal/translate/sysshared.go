package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// Shared memory in a concurrent program (step 3 of docs/design/tla.md).
//
// A variable that two goroutines can use is a cell of the state
// (Conc.St.cells), and its local holds the address of the cell. A read is
// the instruction .load and a write is .store: each is a step that the
// other goroutines can see, and Conc.raced finds two of them in conflict.
//
// The variables that are cells:
//   - an integer or a boolean with &x in the program;
//   - an integer or a boolean that a function literal uses, and that the
//     program assigns after its declaration;
//   - a variable of the type atomic.Int32, atomic.Int64 or atomic.Bool;
//   - each field of a struct that is an integer, a boolean, a channel, a
//     pointer to an integer or a boolean, or one of the atomic types.
//
// A struct, and a pointer to a struct, is one local for each field (the
// fields of a field that is a struct come in its place): the address of the
// cell of the field, or the handle of a field that is a wait group or lock.
// So p := &c copies the locals, and both names use the
// same cells.

// sysLit gives the function of a system for a function literal that a go
// statement starts. Its parameters are those of the literal, and then the
// variables of the functions around it that it uses (sysCaptures).
func (t *translator) sysLit(lit *ast.FuncLit) *ast.FuncDecl {
	if fd, ok := t.sysLits[lit]; ok {
		return fd
	}
	if t.sysLits == nil {
		t.sysLits = map[*ast.FuncLit]*ast.FuncDecl{}
		t.sysLitOf = map[*ast.FuncDecl]*ast.FuncLit{}
	}
	fd := &ast.FuncDecl{Name: &ast.Ident{NamePos: lit.Pos(), Name: "func"}, Type: lit.Type, Body: lit.Body}
	t.sysLits[lit] = fd
	t.sysLitOf[fd] = lit
	return fd
}

// sysTarget gives the function or the method of the package that a call
// calls, or nil.
func (t *translator) sysTarget(c *ast.CallExpr, byObj map[types.Object]*ast.FuncDecl) *ast.FuncDecl {
	switch fn := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		if obj := t.info.Uses[fn]; obj != nil {
			if fd, ok := byObj[obj]; ok && fd.Recv == nil {
				return fd
			}
		}
	case *ast.SelectorExpr:
		if f, ok := t.info.Uses[fn.Sel].(*types.Func); ok {
			if fd, ok := byObj[f]; ok && fd.Recv != nil {
				return fd
			}
		}
	}
	return nil
}

// sysCaptures gives the variables of the functions around a function
// literal that the literal uses, in the order of their first use.
func (t *translator) sysCaptures(lit *ast.FuncLit) []types.Object {
	var out []types.Object
	seen := map[types.Object]bool{}
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || v.Pkg() != t.pkg || v.Parent() == t.pkg.Scope() || seen[v] {
			return true
		}
		if lit.Pos() <= v.Pos() && v.Pos() < lit.End() {
			return true // a variable of the literal
		}
		seen[v] = true
		out = append(out, v)
		return true
	})
	return out
}

// sysAnalyze finds the variables of the functions of a system that are
// cells of shared memory (t.sysCells), and those that the program assigns
// after their declaration (t.sysAssigned).
func (t *translator) sysAnalyze(order []*ast.FuncDecl) {
	t.sysCells = map[types.Object]bool{}
	t.sysAssigned = map[types.Object]bool{}
	t.sysFlat = map[types.Object]bool{}
	t.sysParamObj = map[types.Object]bool{}
	t.sysGiven = map[types.Object]bool{}
	addr := map[types.Object]bool{}
	captured := map[types.Object]bool{}
	part := map[types.Object]bool{} // a part of the variable is assigned
	// root gives the variable that a field or an element is a part of.
	var root func(e ast.Expr) types.Object
	root = func(e ast.Expr) types.Object {
		switch e := ast.Unparen(e).(type) {
		case *ast.Ident:
			return t.info.Uses[e]
		case *ast.IndexExpr:
			return root(e.X)
		case *ast.SelectorExpr:
			if _, ok := t.info.Selections[e]; ok {
				return root(e.X)
			}
		}
		return nil
	}
	// Go 1.22 makes a new variable for each iteration of a for loop, and the
	// post statement changes the new one. So i++ in the post statement is no
	// change of the variable that a function literal of the body has.
	assign := func(e ast.Expr) {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			if obj := t.info.Uses[id]; obj != nil {
				t.sysAssigned[obj] = true
			}
			return
		}
		if obj := root(e); obj != nil {
			part[obj] = true
		}
	}
	for _, fd := range order {
		ft := fd.Type
		if lit := t.sysLitOf[fd]; lit != nil {
			ft = lit.Type
		}
		for _, f := range ft.Params.List {
			for _, id := range f.Names {
				if obj := t.info.Defs[id]; obj != nil {
					t.sysParamObj[obj] = true
				}
			}
		}
	}
	for _, fd := range order {
		if t.sysLitOf[fd] != nil || fd.Body == nil {
			continue // a literal is in the body of its function
		}
		post := map[ast.Stmt]map[types.Object]bool{}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ForStmt:
				if init, ok := n.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE && n.Post != nil && !t.sharedLoopVars(n.Pos()) {
					defs := map[types.Object]bool{}
					for _, l := range init.Lhs {
						if id, ok := l.(*ast.Ident); ok && t.info.Defs[id] != nil {
							defs[t.info.Defs[id]] = true
						}
					}
					post[n.Post] = defs
				}
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					if id, ok := ast.Unparen(l).(*ast.Ident); ok && post[n][t.info.Uses[id]] {
						continue
					}
					assign(l)
				}
			case *ast.IncDecStmt:
				if id, ok := ast.Unparen(n.X).(*ast.Ident); ok && post[n][t.info.Uses[id]] {
					break
				}
				assign(n.X)
			case *ast.RangeStmt:
				if n.Tok == token.ASSIGN {
					if n.Key != nil {
						assign(n.Key)
					}
					if n.Value != nil {
						assign(n.Value)
					}
				}
				if n.Tok == token.DEFINE && t.sharedLoopVars(n.Pos()) {
					// Before Go 1.22 the loop assigns one variable in each
					// iteration.
					for _, e := range []ast.Expr{n.Key, n.Value} {
						if id, ok := e.(*ast.Ident); ok && t.info.Defs[id] != nil {
							t.sysAssigned[t.info.Defs[id]] = true
						}
					}
				}
			case *ast.UnaryExpr:
				if n.Op != token.AND {
					break
				}
				if id, ok := ast.Unparen(n.X).(*ast.Ident); ok {
					if obj := t.info.Uses[id]; obj != nil {
						addr[obj] = true
					}
				}
				// &c and &c.f: the struct c has one local for each field.
				if obj := root(n.X); obj != nil {
					t.sysFlat[obj] = true
				}
			case *ast.CallExpr:
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "delete" {
						assign(n.Args[0])
					}
				}
				// c.M() for a method of *T: the same as (&c).M().
				if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok {
					if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
						if obj := root(sel.X); obj != nil {
							t.sysFlat[obj] = true
						}
					}
				}
			case *ast.GoStmt:
				for _, a := range n.Call.Args {
					if obj := root(a); obj != nil && sysHasRef(t.info.TypeOf(a)) {
						t.sysGiven[obj] = true
					}
				}
			case *ast.FuncLit:
				for _, obj := range t.sysCaptures(n) {
					t.sysGiven[obj] = true
					captured[obj] = true
					t.sysFlat[obj] = true
				}
			}
			return true
		})
	}
	// A struct with one local for each field keeps them when a field
	// changes. Each other variable with a part that changes is assigned.
	for obj := range part {
		if _, ptr := obj.Type().(*types.Pointer); sysStruct(obj.Type()) != nil && (ptr || !sysVal(obj.Type()) || t.sysFlat[obj]) {
			continue
		}
		t.sysAssigned[obj] = true
	}
	// cell says that a shared variable of the type is one cell: an integer,
	// a boolean, a string, an array, a slice and a map.
	cell := func(ty types.Type) bool {
		if sysIntBool(ty) {
			return true
		}
		_, isChan := ty.Underlying().(*types.Chan)
		return sysVal(ty) && !isChan && sysStruct(ty) == nil
	}
	for obj := range addr {
		if cell(obj.Type()) {
			t.sysCells[obj] = true
		}
	}
	for obj := range captured {
		if cell(obj.Type()) && t.sysAssigned[obj] {
			t.sysCells[obj] = true
		}
	}
}

// sysIntBool says that the type is an integer or a boolean: a value of the model.
func sysIntBool(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean) != 0
}

// sysAtomic says that the type is atomic.Int32, atomic.Int64 or
// atomic.Bool, or a pointer to one.
func sysAtomic(ty types.Type) bool {
	if p, ok := ty.(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := ty.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "sync/atomic" {
		return false
	}
	switch n.Obj().Name() {
	case "Int32", "Int64", "Bool":
		return true
	}
	return false
}

// sysStruct gives the struct type of a struct or of a pointer to a struct,
// or nil. The types of sync and sync/atomic are not structs here.
func sysStruct(ty types.Type) *types.Struct {
	ty = types.Unalias(ty)
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil {
		if p := n.Obj().Pkg().Path(); p == "sync" || p == "sync/atomic" {
			return nil
		}
	}
	st, _ := ty.Underlying().(*types.Struct)
	if st == nil || st.NumFields() == 0 {
		return nil
	}
	return st
}

// fieldKind says what the local of a field of a struct holds: "cell" (the
// address of its cell), "handle" (a wait group or lock),
// "struct" (the locals of its fields come in its place) or "bad" (a type
// that the model does not have).
func (sf *sysFunc) fieldKind(ty types.Type) string {
	if p, ok := ty.(*types.Pointer); ok {
		if sysIntBool(p.Elem()) {
			return "cell"
		}
		return "bad"
	}
	switch sf.kind(ty) {
	case "wg", "mutex", "rwmutex":
		return "handle"
	case "chan":
		return "cell"
	}
	switch {
	case sysAtomic(ty):
		return "cell"
	case sysStruct(ty) != nil:
		return "struct"
	case sysIntBool(ty):
		return "cell"
	case sysVal(ty):
		// A string, an array, a slice or a map: one cell with the value.
		return "cell"
	}
	return "bad"
}

// width gives the number of locals of a variable of the type.
func (sf *sysFunc) width(ty types.Type) int {
	st := sysStruct(ty)
	if st == nil {
		return 1
	}
	n := 0
	for i := 0; i < st.NumFields(); i++ {
		if ft := st.Field(i).Type(); sf.fieldKind(ft) == "struct" {
			n += sf.width(ft)
		} else {
			n++
		}
	}
	return n
}

// isCell says that the local of the variable holds the address of a cell.
func (sf *sysFunc) isCell(obj types.Object) bool {
	if sf.t.sysCells[obj] {
		return true
	}
	_, ptr := obj.Type().(*types.Pointer)
	return !ptr && sysAtomic(obj.Type())
}

// obj gives the variable of a name.
func (sf *sysFunc) obj(id *ast.Ident) types.Object {
	if sf.invInfo != nil {
		// A //lean:always condition: a variable of the function gets its
		// locals here, before the function is translated.
		o := sf.invInfo.Uses[id]
		if v, ok := o.(*types.Var); ok && !v.IsField() && v.Pkg() == sf.t.pkg && v.Parent() != sf.t.pkg.Scope() {
			sf.local(v)
		}
		return o
	}
	if o := sf.t.info.Defs[id]; o != nil {
		return o
	}
	return sf.t.info.Uses[id]
}

// tupleOf gives the first local and the type of the struct that an
// expression is, or points to: c, &c, *c, and a field of these that is a
// struct.
func (sf *sysFunc) tupleOf(e ast.Expr) (int, *types.Struct, bool) {
	switch e := ast.Unparen(e).(type) {
	case *ast.StarExpr:
		return sf.tupleOf(e.X)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return sf.tupleOf(e.X)
		}
	case *ast.Ident:
		obj := sf.obj(e)
		if obj == nil {
			break
		}
		if i, ok := sf.locals[obj]; ok {
			if st := sysStruct(obj.Type()); st != nil && sf.flat(obj) {
				return i, st, true
			}
		}
	case *ast.SelectorExpr:
		if slot, ft, kind, ok := sf.field(e); ok && kind == "struct" {
			return slot, sysStruct(ft), true
		}
	}
	return 0, nil, false
}

// field gives the local of the field x.f of a struct, the type of the
// field, and its kind (see fieldKind).
func (sf *sysFunc) field(e *ast.SelectorExpr) (int, types.Type, string, bool) {
	base, st, ok := sf.tupleOf(e.X)
	if !ok {
		return 0, nil, "", false
	}
	off := 0
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Name() == e.Sel.Name {
			return base + off, f.Type(), sf.fieldKind(f.Type()), true
		}
		off += sf.width(f.Type())
	}
	return 0, nil, "", false
}

// addr gives the address of a shared place: a variable that is a cell, a
// field of a struct, or *p. ok is false if the expression is not one.
func (sf *sysFunc) addr(e ast.Expr) (string, bool) {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.obj(e)
		if obj == nil {
			break
		}
		if i, ok := sf.locals[obj]; ok && sf.isCell(obj) {
			return fmt.Sprintf("(.var %d)", i), true
		}
	case *ast.StarExpr:
		tv, ok := sf.t.info.Types[e.X]
		if !ok && sf.invInfo != nil {
			tv, ok = sf.invInfo.Types[e.X]
		}
		if !ok {
			break
		}
		if p, ok := tv.Type.(*types.Pointer); ok && (sysIntBool(p.Elem()) || sysAtomic(p.Elem())) {
			return sf.expr(e.X), true
		}
	case *ast.SelectorExpr:
		if slot, _, kind, ok := sf.field(e); ok {
			if kind == "cell" {
				return fmt.Sprintf("(.var %d)", slot), true
			}
			if kind == "bad" {
				sf.errorf(e, "the field "+e.Sel.Name+" (a field is an integer, a boolean, a string, a channel, an array, a slice, a map, a pointer to an integer, a sync.Mutex, a sync.RWMutex, a sync.WaitGroup, an atomic type or a struct of these)")
				return "(.lit 0)", true
			}
		}
	}
	return "", false
}

// load reads the cell at the address into a new local.
func (sf *sysFunc) load(at ast.Node, addr string) string {
	tmp := sf.tmp()
	sf.emit(at, fmt.Sprintf(".load %d %s false", tmp, addr))
	return fmt.Sprintf("(.var %d)", tmp)
}

// dst gives the local for the value of an assignment to l, and the
// instructions after it: a write of the cell if l is shared memory, and
// the new cell if l is the declaration of a variable that is a cell.
func (sf *sysFunc) dst(l ast.Expr, at ast.Node) (int, func()) {
	none := func() {}
	if id, ok := ast.Unparen(l).(*ast.Ident); ok {
		if id.Name == "_" {
			return sf.tmp(), none
		}
		obj, isDef := sf.t.info.Defs[id], true
		if obj == nil {
			obj, isDef = sf.t.info.Uses[id], false
		}
		if obj == nil {
			sf.errorf(l, "this assignment target")
			return sf.tmp(), none
		}
		if sf.flat(obj) {
			sf.errorf(at, "this assignment of a struct")
			return sf.tmp(), none
		}
		if !sf.isCell(obj) {
			return sf.local(obj), none
		}
		if sysAtomic(obj.Type()) {
			sf.errorf(at, "an assignment of an atomic value (use its Store method)")
			return sf.tmp(), none
		}
		slot, tmp := sf.local(obj), sf.tmp()
		if isDef {
			return tmp, func() { sf.emit(at, fmt.Sprintf(".alloc %d [(.var %d)]", slot, tmp)) }
		}
		return tmp, func() { sf.emit(at, fmt.Sprintf(".store (.var %d) (.var %d) false", slot, tmp)) }
	}
	if p, ok := sf.placeOf(l); ok {
		tmp := sf.tmp()
		return tmp, func() {
			sf.write(&p, fmt.Sprintf("(.var %d)", tmp), at)
		}
	}
	sf.errorf(l, "this assignment target")
	return sf.tmp(), none
}

// plain gives the local of a variable that a loop or a function
// declares: such a variable cannot be a cell.
func (sf *sysFunc) plain(obj types.Object, at ast.Node, what string) int {
	if sf.isCell(obj) {
		sf.errorf(at, what+" "+obj.Name()+" that is shared (with & or in a function literal that changes it): copy it to a variable first")
	}
	if _, ptr := obj.Type().(*types.Pointer); !ptr && sf.flat(obj) {
		// The struct has one local for each field, and the loop gives one value.
		sf.errorf(at, what+" "+obj.Name()+" that is a struct with a lock in it or a shared one (with & or a method of a pointer): copy it to a variable first")
	}
	return sf.local(obj)
}

// assign translates l = r and l := r for one variable.
func (sf *sysFunc) assign(l, r ast.Expr, at ast.Node) {
	if name := sf.lockValue(sf.t.info.TypeOf(l)); name != "" {
		id, ok := ast.Unparen(l).(*ast.Ident)
		if !ok || sf.t.info.Defs[id] == nil {
			sf.errorf(l, "an assignment to "+name+" that exists")
			return
		}
	}
	if id, ok := ast.Unparen(l).(*ast.Ident); ok && id.Name != "_" {
		if obj := sf.obj(id); obj != nil && sf.flat(obj) {
			if _, ptr := obj.Type().(*types.Pointer); !ptr && sf.t.info.Defs[id] == nil {
				// Go writes the fields that exist, and other goroutines and
				// pointers can have them (issue #949).
				sf.errorf(at, "an assignment to the whole struct "+obj.Name()+", which is shared or has a lock in it (assign its fields)")
				return
			}
			sf.assignStruct(obj, r, at)
			return
		}
	}
	sf.assignCheck(l, r)
	sf.paramCheck(l, at)
	slot, flush := sf.dst(l, at)
	if sf.t.info.Types[r].IsNil() {
		// The nil of the type of l.
		ty := sf.t.info.TypeOf(l)
		if id, ok := ast.Unparen(l).(*ast.Ident); ok && sf.obj(id) != nil {
			ty = sf.obj(id).Type()
		}
		sf.emit(at, fmt.Sprintf(".assign %d %s", slot, sf.nilOf(ty, r)))
	} else {
		sf.assignTo(slot, r, at)
	}
	flush()
}

// assignStruct translates c := T{...}, c := &T{...}, c := new(T) and
// p := &c for a struct type T.
func (sf *sysFunc) assignStruct(obj types.Object, r ast.Expr, at ast.Node) {
	base := sf.local(obj)
	st := sysStruct(obj.Type())
	_, ptr := obj.Type().(*types.Pointer)
	r = ast.Unparen(r)
	lit, isLit := r.(*ast.CompositeLit)
	if u, ok := r.(*ast.UnaryExpr); ok && u.Op == token.AND {
		lit, isLit = ast.Unparen(u.X).(*ast.CompositeLit)
	}
	if isLit {
		sf.allocStruct(base, st, lit, at)
		return
	}
	if c, ok := r.(*ast.CallExpr); ok && sf.newOfType(c) {
		sf.allocStruct(base, st, nil, at)
		return
	}
	if from, _, ok := sf.tupleOf(r); ok && ptr {
		if _, isPtr := sf.t.info.Types[r].Type.(*types.Pointer); isPtr {
			for k := 0; k < sf.width(obj.Type()); k++ {
				sf.emit(at, fmt.Sprintf(".assign %d (.var %d)", base+k, from+k))
			}
			return
		}
	}
	if ptr {
		sf.errorf(at, "this value of a pointer to a struct (only &T{...}, new(T), &c and another pointer variable)")
	} else {
		sf.errorf(at, "a copy of a struct (use a pointer to it)")
	}
}

// allocStruct makes the cells and the handles of a new struct, and sets
// the locals of its fields. lit gives the values of the fields, or is nil.
func (sf *sysFunc) allocStruct(base int, st *types.Struct, lit *ast.CompositeLit, at ast.Node) {
	var inits []string
	var cells []int
	var walk func(base int, st *types.Struct, lit *ast.CompositeLit)
	walk = func(base int, st *types.Struct, lit *ast.CompositeLit) {
		// The value of each field in the literal.
		vals := map[string]ast.Expr{}
		if lit != nil {
			for i, el := range lit.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					if k, ok := kv.Key.(*ast.Ident); ok {
						vals[k.Name] = kv.Value
					}
				} else if i < st.NumFields() {
					vals[st.Field(i).Name()] = el
				}
			}
		}
		off := 0
		for i := 0; i < st.NumFields(); i++ {
			f := st.Field(i)
			val := vals[f.Name()]
			switch sf.fieldKind(f.Type()) {
			case "struct":
				var sub *ast.CompositeLit
				if val != nil {
					var ok bool
					if sub, ok = ast.Unparen(val).(*ast.CompositeLit); !ok {
						sf.errorf(val, "a copy of a struct")
					}
				}
				walk(base+off, sysStruct(f.Type()), sub)
				off += sf.width(f.Type())
				continue
			case "handle":
				if val != nil {
					sf.errorf(val, "a value for a wait group or lock field")
				}
				sf.makeSync(at, sf.kind(f.Type()), base+off)
			case "cell":
				init := "(.lit 0)"
				if !sysAtomic(f.Type()) {
					if _, ptr := f.Type().(*types.Pointer); !ptr {
						init = sf.zero(f.Type()) // a nil channel is -1
					}
				}
				if val != nil && sf.t.info.Types[val].IsNil() {
					init = sf.nilOf(f.Type(), val)
				} else if val != nil {
					sf.copyCheck(val)
					tmp := sf.tmp()
					sf.assignTo(tmp, val, at)
					init = fmt.Sprintf("(.var %d)", tmp)
				}
				inits = append(inits, init)
				cells = append(cells, base+off)
			default:
				// A field that the model does not have: a use of it is an error.
				if val != nil {
					sf.errorf(val, "a value for the field "+f.Name())
				}
			}
			off++
		}
	}
	walk(base, st, lit)
	if len(cells) == 0 {
		return
	}
	first := sf.tmp()
	sf.emit(at, fmt.Sprintf(".alloc %d [%s]", first, strings.Join(inits, ", ")))
	for j, slot := range cells {
		sf.emit(at, fmt.Sprintf(".assign %d (.add (.var %d) (.lit %d))", slot, first, j))
	}
}

// args gives the arguments of a call or a go of the function fd: the
// receiver of a method, and then each argument. A pointer to a struct is
// the locals of its fields.
func (sf *sysFunc) args(c *ast.CallExpr, fd *ast.FuncDecl) []string {
	var out []string
	tuple := func(e ast.Expr, path []int) {
		from, st, ok := sf.tupleOf(e)
		if !ok {
			sf.errorf(e, "this value of a pointer to a struct (only &c and a pointer variable)")
			return
		}
		for _, k := range path {
			// A method of an embedded struct: its receiver is that field
			// (issue #951).
			for i := 0; i < k; i++ {
				from += sf.width(st.Field(i).Type())
			}
			f := st.Field(k)
			if st = sysStruct(f.Type()); sf.fieldKind(f.Type()) != "struct" {
				sf.errorf(e, "a method of the embedded field "+f.Name()+" (only an embedded struct that is not a pointer)")
				return
			}
		}
		n := 0
		for i := 0; i < st.NumFields(); i++ {
			n += sf.width(st.Field(i).Type())
		}
		for k := 0; k < n; k++ {
			out = append(out, fmt.Sprintf("(.var %d)", from+k))
		}
	}
	if fd.Recv != nil {
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
			var path []int
			if s := sf.t.info.Selections[sel]; s != nil {
				path = s.Index()[:len(s.Index())-1]
			}
			tuple(sel.X, path)
		}
	}
	for i, a := range c.Args {
		ty := sf.t.info.Types[a].Type
		if flatType(ty) {
			if _, ptr := ty.(*types.Pointer); !ptr {
				sf.errorf(a, "a copy of a struct (use a pointer to it)")
				continue
			}
			tuple(a, nil)
			continue
		}
		if sig, ok := sf.t.info.Types[c.Fun].Type.(*types.Signature); ok && i < sig.Params().Len() {
			out = append(out, sf.exprOf(a, sig.Params().At(i).Type())) // nil is the nil of the parameter
			continue
		}
		out = append(out, sf.expr(a))
	}
	return out
}

// captureArgs gives the arguments of a go of a function literal for the
// variables that the literal uses. A variable that is a cell gives its
// address. Each other variable gives its value: so it must not change after
// its declaration.
func (sf *sysFunc) captureArgs(lit *ast.FuncLit, at ast.Node) []string {
	var out []string
	for _, obj := range sf.t.sysCaptures(lit) {
		i, ok := sf.locals[obj]
		if !ok {
			sf.errorf(at, "the name "+obj.Name()+" in a function literal")
			continue
		}
		if sf.t.sysAssigned[obj] && !sf.isCell(obj) {
			sf.errorf(at, "the variable "+obj.Name()+" in a function literal, which the program assigns after its declaration (only an integer, a boolean, a string, an array, a slice or a map can be shared this way)")
		}
		if sysHasRef(obj.Type()) && sf.t.sysParamObj[obj] && !sf.flat(obj) {
			// The caller of the function has the elements too.
			sf.errorf(at, "the slice or map parameter "+obj.Name()+" in a function literal (copy it with slices.Clone or maps.Clone first)")
		}
		for k := 0; k < sf.widthOf(obj); k++ {
			out = append(out, fmt.Sprintf("(.var %d)", i+k))
		}
	}
	return out
}

// atomicCall translates a call of sync/atomic: the functions AddInt64,
// LoadInt64, StoreInt64, CompareAndSwapInt64 and SwapInt64 (and Int32), and
// the methods Add, Load, Store, CompareAndSwap and Swap of atomic.Int32,
// atomic.Int64 and atomic.Bool. It gives the result of the call.
func (sf *sysFunc) atomicCall(c *ast.CallExpr) (string, bool) {
	t := sf.t
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", false
	}
	var op, addr string
	bits := 64
	args := c.Args
	if id, ok := ast.Unparen(sel.X).(*ast.Ident); ok {
		if pn, ok := t.info.Uses[id].(*types.PkgName); ok {
			if pn.Imported().Path() != "sync/atomic" || len(c.Args) == 0 {
				return "", false
			}
			for _, suffix := range []string{"Int32", "Int64"} {
				if name := sel.Sel.Name; strings.HasSuffix(name, suffix) {
					op = strings.TrimSuffix(name, suffix)
					if suffix == "Int32" {
						bits = 32
					}
				}
			}
			switch op {
			case "Add", "Load", "Store", "CompareAndSwap", "Swap":
			default:
				return "", false
			}
			addr, args = sf.expr(c.Args[0]), c.Args[1:]
		}
	}
	if op == "" {
		xt, ok := t.info.Types[sel.X]
		if !ok || !sysAtomic(xt.Type) {
			return "", false
		}
		op = sel.Sel.Name
		if strings.HasSuffix(xt.Type.String(), "Int32") {
			bits = 32
		}
		if _, ptr := xt.Type.(*types.Pointer); ptr {
			addr = sf.expr(sel.X)
		} else if a, ok := sf.addr(sel.X); ok {
			addr = a
		} else {
			sf.errorf(sel.X, "this atomic value")
			return "(.lit 0)", true
		}
	}
	want := map[string]int{"Add": 1, "Load": 0, "Store": 1, "CompareAndSwap": 2, "Swap": 1}
	if n, ok := want[op]; !ok || n != len(args) {
		return "", false
	}
	var vals []string
	for _, a := range args {
		vals = append(vals, sf.expr(a))
	}
	dst := sf.tmp()
	switch op {
	case "Add":
		sf.emit(c, fmt.Sprintf(".atomicAdd %d %s %s %d", dst, addr, vals[0], bits))
	case "Load":
		sf.emit(c, fmt.Sprintf(".load %d %s true", dst, addr))
	case "Store":
		sf.emit(c, fmt.Sprintf(".store %s %s true", addr, vals[0]))
	case "CompareAndSwap":
		sf.emit(c, fmt.Sprintf(".cas %d %s %s %s", dst, addr, vals[0], vals[1]))
	case "Swap":
		sf.emit(c, fmt.Sprintf(".swap %d %s %s", dst, addr, vals[0]))
	}
	return fmt.Sprintf("(.var %d)", dst), true
}

// seqStructs gives the type declarations without those that only
// the functions of the concurrent programs use: a struct of a concurrent
// program is locals and cells of its state machine (see the top of this
// file), and it can have fields that the model of sequential code does not
// have (a channel, a sync.WaitGroup).
func (t *translator) seqStructs(structs []*ast.TypeSpec, files []*ast.File, members map[*ast.FuncDecl]bool) []*ast.TypeSpec {
	if len(members) == 0 {
		return structs
	}
	decl := map[types.Object]*ast.TypeSpec{}
	for _, ts := range structs {
		decl[t.info.Defs[ts.Name]] = ts
	}
	// uses gives the declared types that a node names.
	uses := func(n ast.Node, into map[types.Object]bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			if id, ok := m.(*ast.Ident); ok {
				if obj := t.info.Uses[id]; obj != nil && decl[obj] != nil {
					into[obj] = true
				}
			}
			return true
		})
	}
	inSys, inSeq := map[types.Object]bool{}, map[types.Object]bool{}
	for _, f := range files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if members[d] {
					uses(d, inSys)
				} else {
					uses(d, inSeq)
				}
			case *ast.GenDecl:
				if d.Tok != token.TYPE {
					uses(d, inSeq)
				}
			}
		}
	}
	// A type that a type of a concurrent program names is one too, and a
	// type that a type of sequential code names is of sequential code.
	spread := func(set map[types.Object]bool, from func(types.Object) bool) {
		for changed := true; changed; {
			changed = false
			for obj, ts := range decl {
				if !from(obj) {
					continue
				}
				named := map[types.Object]bool{}
				uses(ts.Type, named)
				for o := range named {
					if !set[o] {
						set[o], changed = true, true
					}
				}
			}
		}
	}
	spread(inSys, func(o types.Object) bool { return inSys[o] })
	spread(inSeq, func(o types.Object) bool { return inSeq[o] || !inSys[o] })
	var out []*ast.TypeSpec
	for _, ts := range structs {
		if obj := t.info.Defs[ts.Name]; inSys[obj] && !inSeq[obj] {
			continue
		}
		out = append(out, ts)
	}
	return out
}
