package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
)

// Values in a concurrent program (step 4 of docs/design/tla.md).
//
// A value of the model (Conc.Val) is an integer or a list of values. A
// struct and an array are the list of their fields or elements, a slice is
// the list of its elements, and a map is the list of its entries in the
// order of the keys. A string is the number of its constant (sysString).
//
// In Go a slice and a map are references: two variables can name the same
// elements. In the model each one is a value with one owner. The two are
// the same when no value is copied, so a copy of a value with a slice or a
// map in it is an error (copyCheck), and slices.Clone and maps.Clone make a
// true copy in both.

// sysVal says that a value of the type is one Conc.Val.
func sysVal(ty types.Type) bool {
	return sysValSeen(ty, map[types.Type]bool{})
}

func sysValSeen(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if on, ok := seen[ty]; ok {
		return !on // false for a type that has itself as a part
	}
	seen[ty] = true
	defer func() { seen[ty] = false }()
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil {
		if p := n.Obj().Pkg().Path(); p == "sync" || p == "sync/atomic" {
			return false
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Chan:
		return true
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !sysValSeen(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	case *types.Array:
		return sysValSeen(u.Elem(), seen)
	case *types.Slice:
		return sysValSeen(u.Elem(), seen)
	case *types.Map:
		k, ok := u.Key().Underlying().(*types.Basic)
		return ok && k.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0 && sysValSeen(u.Elem(), seen)
	}
	return false
}

// sysHasRef says that a value of the type has a slice or a map in it.
func sysHasRef(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if sysHasRef(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return sysHasRef(u.Elem())
	}
	return false
}

// sysString gives the number of a string constant. The empty string is 0,
// the zero value. Two strings are equal exactly when their numbers are, and
// the model has no other operation on a string.
func (t *translator) sysString(s string) int {
	if s == "" {
		return 0
	}
	if n, ok := t.sysStrings[s]; ok {
		return n
	}
	if t.sysStrings == nil {
		t.sysStrings = map[string]int{}
	}
	t.sysStrings[s] = len(t.sysStrings) + 1
	return t.sysStrings[s]
}

// sysConst gives the Conc.Expr of a constant, or "".
func (t *translator) sysConst(v constant.Value) string {
	switch v.Kind() {
	case constant.Bool:
		if constant.BoolVal(v) {
			return "(.lit 1)"
		}
		return "(.lit 0)"
	case constant.Int:
		s := v.ExactString()
		if strings.HasPrefix(s, "-") {
			s = "(" + s + ")"
		}
		return "(.lit " + s + ")"
	case constant.String:
		return fmt.Sprintf("(.lit %d)", t.sysString(constant.StringVal(v)))
	}
	return ""
}

// zero gives the zero value of a type. A nil map is the integer 0, and a
// map that make gives is the empty list: so a write to a nil map can panic.
func (sf *sysFunc) zero(ty types.Type) string {
	if sf.kind(ty) == "chan" {
		return "(.lit (-1))"
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		e := ".nil"
		for i := 0; i < u.NumFields(); i++ {
			e = "(.snoc " + e + " " + sf.zero(u.Field(i).Type()) + ")"
		}
		return e
	case *types.Array:
		e, z := ".nil", sf.zero(u.Elem())
		for i := int64(0); i < u.Len(); i++ {
			e = "(.snoc " + e + " " + z + ")"
		}
		return e
	case *types.Slice:
		return ".nil"
	}
	return "(.lit 0)"
}

// sysBits gives the number of bits of an integer type: int and uint have 64.
func sysBits(ty types.Type) int {
	b, ok := ty.Underlying().(*types.Basic)
	if !ok {
		return 64
	}
	switch b.Kind() {
	case types.Int8, types.Uint8:
		return 8
	case types.Int16, types.Uint16:
		return 16
	case types.Int32, types.Uint32:
		return 32
	}
	return 64
}

// sysWrap gives the value of the integer type for a result that can be out of
// its range, as the arithmetic of Go does (issue #993).
func sysWrap(ty types.Type, e string) string {
	signed := true
	if b, ok := ty.Underlying().(*types.Basic); ok && b.Info()&types.IsUnsigned != 0 {
		signed = false
	}
	return fmt.Sprintf("(.wrap %d %t %s)", sysBits(ty), signed, e)
}

// flat says that the variable is a struct with one local for each field
// (sysshared.go), and not one value: a pointer to a struct, a struct with a
// lock in it, and a struct whose address the program takes.
func (sf *sysFunc) flat(obj types.Object) bool {
	if sysStruct(obj.Type()) == nil {
		return false
	}
	if _, ptr := obj.Type().(*types.Pointer); ptr {
		return true
	}
	return !sysVal(obj.Type()) || sf.t.sysFlat[obj]
}

// flatType says the same for the type of an expression.
func flatType(ty types.Type) bool {
	if sysStruct(ty) == nil {
		return false
	}
	_, ptr := ty.(*types.Pointer)
	return ptr || !sysVal(ty)
}

// widthOf gives the number of locals of a variable.
func (sf *sysFunc) widthOf(obj types.Object) int {
	if sf.flat(obj) {
		return sf.width(obj.Type())
	}
	return 1
}

// check makes the program panic if the condition is false.
func (sf *sysFunc) check(at ast.Node, cond string) {
	ok := sf.newLabel()
	sf.jz(at, "(.not "+cond+")", ok)
	sf.emit(at, ".panic")
	sf.setLabel(ok)
}

// place is a part of a variable that an assignment can write: the variable
// (a local, or a cell of shared memory), and the steps from it to the part.
type place struct {
	slot  int    // the local, if addr is ""
	addr  string // the address of the cell
	obj   types.Object
	steps []placeStep
}

// placeStep is a field (the number k), an element (the index) or an entry
// of a map (the key, and the zero value of the entries).
type placeStep struct {
	kind  string // "field", "index", "key"
	index string
	zero  string
	check func(list string) // the check of an index
	ref   bool              // the container is a slice or a map, not an array
}

// indexCheck gives the check of x[i], for the value list of x: a panic if
// the list has no element i. An array with a constant index needs no check,
// and a constant index is not negative: the Go compiler checks both.
func (sf *sysFunc) indexCheck(e *ast.IndexExpr, i string) func(list string) {
	_, isArray := sf.t.info.Types[e.X].Type.Underlying().(*types.Array)
	constant := sf.t.info.Types[e.Index].Value != nil
	return func(list string) {
		switch {
		case isArray && constant:
		case constant:
			sf.check(e, fmt.Sprintf("(.lt %s (.len %s))", i, list))
		default:
			sf.check(e, fmt.Sprintf("(.mul (.le (.lit 0) %s) (.lt %s (.len %s)))", i, i, list))
		}
	}
}

// placeOf gives the place of an assignment target, or ok false.
func (sf *sysFunc) placeOf(e ast.Expr) (place, bool) {
	t := sf.t
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.obj(e)
		if obj == nil {
			break
		}
		i, ok := sf.locals[obj]
		if !ok || sf.flat(obj) || sysAtomic(obj.Type()) {
			break
		}
		if sf.isCell(obj) {
			return place{addr: fmt.Sprintf("(.var %d)", i), obj: obj}, true
		}
		return place{slot: i, obj: obj}, true
	case *ast.StarExpr:
		if a, ok := sf.addr(e); ok {
			return place{addr: a}, true
		}
	case *ast.SelectorExpr:
		// A field of a struct with one local for each field.
		if a, ok := sf.addr(e); ok {
			return place{addr: a}, true
		}
		xt := t.info.Types[e.X].Type
		st, ok := xt.Underlying().(*types.Struct)
		if !ok || !sysVal(xt) {
			break
		}
		p, ok := sf.placeOf(e.X)
		if !ok {
			break
		}
		for k := 0; k < st.NumFields(); k++ {
			if st.Field(k).Name() == e.Sel.Name {
				p.steps = append(p.steps[:len(p.steps):len(p.steps)], placeStep{kind: "field", index: fmt.Sprintf("(.lit %d)", k)})
				return p, true
			}
		}
	case *ast.IndexExpr:
		xt := t.info.Types[e.X].Type
		if !sysVal(xt) {
			break
		}
		p, ok := sf.placeOf(e.X)
		if !ok {
			break
		}
		step := placeStep{kind: "index", index: sf.expr(e.Index)}
		if sf.freeze && t.info.Types[e.Index].Value == nil {
			tmp := sf.tmp()
			sf.emit(e, fmt.Sprintf(".assign %d %s", tmp, step.index))
			step.index = fmt.Sprintf("(.var %d)", tmp)
		}
		if m, ok := xt.Underlying().(*types.Map); ok {
			step.kind, step.zero, step.ref = "key", sf.zero(m.Elem()), true
		} else {
			_, step.ref = xt.Underlying().(*types.Slice)
			step.check = sf.indexCheck(e, step.index)
		}
		p.steps = append(p.steps[:len(p.steps):len(p.steps)], step)
		return p, true
	}
	return place{}, false
}

// rootValue reads the variable of a place: an expression of its value.
func (sf *sysFunc) rootValue(p place, at ast.Node) string {
	if p.addr != "" {
		return sf.load(at, p.addr)
	}
	return fmt.Sprintf("(.var %d)", p.slot)
}

// writePlace gives a value to the part of a place: the variable gets its
// value with the part changed. root is the value of the variable, and v
// gives the new value of the part from its old value.
func (sf *sysFunc) writePlace(p place, root string, v func(old string) string, at ast.Node) {
	if p.obj != nil && sf.t.sysParamObj[p.obj] && sysHasRef(p.obj.Type()) {
		// In Go the caller sees the change; in the model the parameter is a
		// copy.
		sf.errorf(at, "a change of the parameter "+p.obj.Name()+", which is a slice or a map or has one in it (copy it with slices.Clone or maps.Clone first)")
	}
	var build func(cur string, steps []placeStep) string
	build = func(cur string, steps []placeStep) string {
		if len(steps) == 0 {
			return v(cur)
		}
		s := steps[0]
		switch s.kind {
		case "field":
			return "(.update " + cur + " " + s.index + " " + build("(.index "+cur+" "+s.index+")", steps[1:]) + ")"
		case "index":
			s.check(cur)
			return "(.update " + cur + " " + s.index + " " + build("(.index "+cur+" "+s.index+")", steps[1:]) + ")"
		default:
			// A write to a nil map panics.
			sf.check(at, "(.not (.eq "+cur+" (.lit 0)))")
			return "(.mapSet " + cur + " " + s.index + " " + build("(.mapGet "+cur+" "+s.index+" "+s.zero+")", steps[1:]) + ")"
		}
	}
	val := build(root, p.steps)
	if p.addr != "" {
		sf.emit(at, fmt.Sprintf(".store %s %s false", p.addr, val))
	} else {
		sf.emit(at, fmt.Sprintf(".assign %d %s", p.slot, val))
	}
}

// owned says that the expression gives a new value that no variable has:
// a literal, make, nil, slices.Clone, maps.Clone, a receive, and the result
// of a call.
func (sf *sysFunc) owned(e ast.Expr) bool {
	t := sf.t
	e = ast.Unparen(e)
	if t.info.Types[e].IsNil() {
		return true
	}
	switch e := e.(type) {
	case *ast.CompositeLit:
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			if sysHasRef(t.info.Types[el].Type) && !sf.owned(el) {
				return false
			}
		}
		return true
	case *ast.UnaryExpr:
		return e.Op == token.ARROW
	case *ast.CallExpr:
		if sf.callee(e) != nil || sf.cloneCall(e) {
			return true
		}
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok {
				switch b.Name() {
				case "make":
					return true
				case "append":
					for _, a := range e.Args {
						if sysHasRef(t.info.Types[a].Type) && !sf.owned(a) {
							return false
						}
					}
					return true
				}
			}
		}
	}
	return false
}

// cloneCall says that the call is slices.Clone or maps.Clone.
func (sf *sysFunc) cloneCall(c *ast.CallExpr) bool {
	fn := sf.t.calledFunc(c)
	if fn == nil || fn.Pkg() == nil || len(c.Args) != 1 {
		return false
	}
	return fn.Name() == "Clone" && (fn.Pkg().Path() == "slices" || fn.Pkg().Path() == "maps")
}

// copyCheck rejects a copy of a value with a slice or a map in it: after
// b := a, Go has two names for the same elements, and the model two values.
func (sf *sysFunc) copyCheck(e ast.Expr) {
	tv, ok := sf.t.info.Types[e]
	if name := sf.lockValue(tv.Type); ok && name != "" {
		if !sf.newLock(e) {
			sf.errorf(e, "a copy of "+name+" (use a pointer)")
		}
		return
	}
	if !ok || tv.Type == nil || !sysHasRef(tv.Type) || sf.owned(e) {
		return
	}
	sf.errorf(e, "a copy of a slice or a map, or of a value with one in it (use slices.Clone or maps.Clone: the model has no two names for the same elements)")
}

// localRoot gives the variable that the expression is, or is a part of,
// if it is a variable of the function that is not shared memory.
func (sf *sysFunc) localRoot(e ast.Expr) (types.Object, bool) {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.t.info.Uses[e]
		if obj == nil {
			return nil, false
		}
		if _, ok := sf.locals[obj]; !ok || sf.isCell(obj) || sf.flat(obj) {
			return nil, false
		}
		return obj, true
	case *ast.IndexExpr:
		return sf.localRoot(e.X)
	case *ast.SelectorExpr:
		if _, ok := sf.t.info.Selections[e]; ok {
			return sf.localRoot(e.X)
		}
	}
	return nil, false
}

// frozen says that the expression is a variable that the program does not
// change after its declaration, and that no caller has: two goroutines can
// read it.
func (sf *sysFunc) frozen(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	obj, ok := sf.localRoot(id)
	return ok && !sf.t.sysAssigned[obj] && !sf.t.sysParamObj[obj]
}

// paramCheck rejects a change of a parameter that is a slice or a map, or
// has one in it: in Go the caller can see the change (append can write the
// elements of the caller), and in the model the parameter is a copy.
func (sf *sysFunc) paramCheck(l ast.Expr, at ast.Node) {
	if _, isIdent := ast.Unparen(l).(*ast.Ident); !isIdent {
		return // writePlace has the check for a part
	}
	// Also a parameter of the function around a function literal.
	if obj := sf.obj(ast.Unparen(l).(*ast.Ident)); obj != nil && sf.t.sysParamObj[obj] && sysHasRef(obj.Type()) {
		sf.errorf(at, "a change of the parameter "+obj.Name()+", which is a slice or a map or has one in it (copy it with slices.Clone or maps.Clone first)")
	}
}

// sendValue gives the value of a send. The receiver gets the elements of a
// slice or a map, so the sender must not keep them.
func (sf *sysFunc) sendValue(s *ast.SendStmt) string {
	sf.copyCheck(s.Value)
	if c, ok := sf.t.info.Types[s.Chan].Type.Underlying().(*types.Chan); ok {
		return sf.exprOf(s.Value, c.Elem())
	}
	return sf.expr(s.Value)
}

// operands checks the types of a binary operator: the model has the
// arithmetic and the order of integers only, and no comparison of a slice.
func (sf *sysFunc) operands(e *ast.BinaryExpr, info *types.Info) bool {
	xt, yt := info.Types[e.X].Type, info.Types[e.Y].Type
	if e.Op == token.EQL || e.Op == token.NEQ {
		for _, ty := range []types.Type{xt, yt} {
			if _, ok := ty.Underlying().(*types.Slice); ok {
				// An empty slice that is not nil is the same value as nil.
				sf.errorf(e, "a comparison of a slice with nil (use len)")
				return false
			}
			if flatType(ty) {
				sf.errorf(e, "a comparison of pointers to structs, or of structs with a lock in them")
				return false
			}
		}
		return true
	}
	if !sysIntBool(xt) || !sysIntBool(yt) {
		sf.errorf(e, "the operator "+e.Op.String()+" for a value that is not an integer")
		return false
	}
	return true
}

// rangeList translates for i, v := range x for a slice or an array x. Go
// computes x once, and reads each element when its iteration starts. The
// model reads x in each iteration, which is the same if the loop does not
// change x and no other goroutine can.
func (sf *sysFunc) rangeList(s *ast.RangeStmt, index map[*ast.FuncDecl]int) {
	t := sf.t
	if s.Tok == token.ASSIGN {
		sf.errorf(s, "range with = (use :=)")
		sf.insideRange(s)
		return
	}
	var x string
	if sf.owned(s.X) {
		tmp := sf.tmp()
		sf.assignTo(tmp, s.X, s)
		x = fmt.Sprintf("(.var %d)", tmp)
	} else {
		obj, ok := sf.localRoot(s.X)
		if !ok {
			sf.errorf(s, "range over a shared slice or array (copy it to a variable with slices.Clone first)")
			sf.insideRange(s)
			return
		}
		// The variable, and the ones in its indexes: range xs[k].
		inX := map[types.Object]bool{obj: true}
		ast.Inspect(s.X, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] != nil {
				inX[t.info.Uses[id]] = true
			}
			return true
		})
		changed := false
		ast.Inspect(s.Body, func(n ast.Node) bool {
			var targets []ast.Expr
			switch n := n.(type) {
			case *ast.AssignStmt:
				targets = n.Lhs
			case *ast.IncDecStmt:
				targets = []ast.Expr{n.X}
			case *ast.CallExpr:
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "delete" {
						targets = n.Args[:1]
					}
				}
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l != nil {
						targets = append(targets, l)
					}
				}
			}
			for _, l := range targets {
				for {
					switch u := ast.Unparen(l).(type) {
					case *ast.IndexExpr:
						l = u.X
						continue
					case *ast.SelectorExpr:
						l = u.X
						continue
					case *ast.Ident:
						if inX[t.info.Uses[u]] {
							changed = true
						}
					}
					break
				}
			}
			return true
		})
		if changed {
			sf.errorf(s, "range over "+obj.Name()+", which the loop changes (use a loop with an index)")
			sf.insideRange(s)
			return
		}
		x = sf.expr(s.X)
	}
	elem := t.info.Types[s.X].Type.Underlying()
	var et types.Type
	if a, ok := elem.(*types.Array); ok {
		et = a.Elem()
	} else {
		et = elem.(*types.Slice).Elem()
	}
	i, key := sf.counter(s)
	v := -1
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		if sysHasRef(et) {
			sf.errorf(s, "a loop variable that is a copy of a slice or a map (use the index)")
			sf.insideRange(s)
			return
		}
		v = sf.plain(sf.obj(id), s, "a loop variable")
	}
	top, cont, end := sf.newLabel(), sf.newLabel(), sf.newLabel()
	sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", i))
	sf.setLabel(top)
	sf.jz(s, fmt.Sprintf("(.lt (.var %d) (.len %s))", i, x), end)
	if key != i {
		sf.emit(s, fmt.Sprintf(".assign %d (.var %d)", key, i))
	}
	if v >= 0 {
		sf.emit(s, fmt.Sprintf(".assign %d (.index %s (.var %d))", v, x, i))
	}
	sf.loops = append(sf.loops, loopLabels{brk: end, cont: cont})
	sf.block(s.Body.List, index)
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.setLabel(cont)
	sf.emit(s, fmt.Sprintf(".assign %d (.add (.var %d) (.lit 1))", i, i))
	sf.jmp(s, top)
	sf.setLabel(end)
}

// forallRewrite gives Go syntax to the quantifier of a //lean:always
// condition: "forall i < n :: body" is "(func(i int) bool { return body })(n)".
// The body goes to the end of the condition, or to the ) that closes the
// ( before the forall.
func forallRewrite(s string) string {
	for p := 0; p+6 <= len(s); p++ {
		if s[p] == '"' {
			// A string constant.
			for p++; p < len(s) && s[p] != '"'; p++ {
				if s[p] == '\\' {
					p++
				}
			}
			continue
		}
		if s[p:p+6] != "forall" || (p > 0 && isWord(s[p-1])) || (p+6 < len(s) && isWord(s[p+6])) {
			continue
		}
		rest := s[p+6:]
		lt := strings.Index(rest, "<")
		if lt < 0 {
			return s
		}
		name := strings.TrimSpace(rest[:lt])
		depth, sep, end := 0, -1, len(rest)
	scan:
		for i := lt + 1; i < len(rest); i++ {
			switch rest[i] {
			case '(', '[', '{':
				depth++
			case ')', ']', '}':
				if depth == 0 {
					end = i
					break scan
				}
				depth--
			case ':':
				if depth == 0 && sep < 0 && i+1 < len(rest) && rest[i+1] == ':' {
					sep = i
				}
			}
		}
		if sep < 0 || name == "" {
			return s
		}
		bound, body := strings.TrimSpace(rest[lt+1:sep]), rest[sep+2:end]
		return s[:p] + "(func(" + name + " int) bool { return " + forallRewrite(body) + " })(" + bound + ")" + forallRewrite(rest[end:])
	}
	return s
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// samePlace says that an assignment x = append(x, ...) or x = x[a:b] has
// the same place on both sides: the value has one owner before and after.
// The same text with a call or a receive in it can be two places:
// s[n.Add(1)] = s[n.Add(1)][:1] (issue #1123).
func (sf *sysFunc) samePlace(l, r ast.Expr) bool {
	if types.ExprString(ast.Unparen(l)) != types.ExprString(ast.Unparen(r)) {
		return false
	}
	same := true
	ast.Inspect(l, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			b, _ := ast.Unparen(n.Fun).(*ast.Ident)
			_, builtin := sf.t.info.Uses[b].(*types.Builtin) // len
			same = same && builtin
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				same = false
			}
		}
		return same
	})
	return same
}

// assignCheck is copyCheck for l = r.
func (sf *sysFunc) assignCheck(l, r ast.Expr) {
	switch r := ast.Unparen(r).(type) {
	case *ast.SliceExpr:
		if sf.samePlace(l, r.X) {
			return
		}
	case *ast.CallExpr:
		if id, ok := ast.Unparen(r.Fun).(*ast.Ident); ok && len(r.Args) > 0 {
			if b, ok := sf.t.info.Uses[id].(*types.Builtin); ok && b.Name() == "append" && sf.samePlace(l, r.Args[0]) {
				for _, a := range r.Args[1:] {
					sf.copyCheck(a)
				}
				return
			}
		}
	}
	sf.copyCheck(r)
}

// valueExpr translates the expressions of step 4: a literal of a struct,
// an array, a slice or a map, len, make, append, slices.Clone, maps.Clone,
// an element, a field of a struct value, and a part of a slice.
func (sf *sysFunc) valueExpr(e ast.Expr) (string, bool) {
	t := sf.t
	switch e := e.(type) {
	case *ast.CompositeLit:
		ty := t.info.Types[e].Type
		if !sysVal(ty) {
			return "", false
		}
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			sf.copyCheck(el)
		}
		switch u := ty.Underlying().(type) {
		case *types.Struct:
			vals := map[string]ast.Expr{}
			for i, el := range e.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					vals[kv.Key.(*ast.Ident).Name] = kv.Value
				} else {
					vals[u.Field(i).Name()] = el
				}
			}
			out := ".nil"
			for i := 0; i < u.NumFields(); i++ {
				f := u.Field(i)
				v := sf.zero(f.Type())
				if val := vals[f.Name()]; val != nil {
					v = sf.exprOf(val, f.Type())
				}
				out = "(.snoc " + out + " " + v + ")"
			}
			return out, true
		case *types.Slice, *types.Array:
			var elem types.Type
			n := int64(len(e.Elts))
			if a, ok := u.(*types.Array); ok {
				elem, n = a.Elem(), a.Len()
			} else {
				elem = u.(*types.Slice).Elem()
			}
			out := ".nil"
			for i := int64(0); i < n; i++ {
				v := sf.zero(elem)
				if i < int64(len(e.Elts)) {
					if _, ok := e.Elts[i].(*ast.KeyValueExpr); ok {
						sf.errorf(e, "a literal with indexes")
						return "(.lit 0)", true
					}
					v = sf.exprOf(e.Elts[i], elem)
				}
				out = "(.snoc " + out + " " + v + ")"
			}
			return out, true
		case *types.Map:
			out := ".nil"
			for _, el := range e.Elts {
				kv := el.(*ast.KeyValueExpr)
				out = "(.mapSet " + out + " " + sf.expr(kv.Key) + " " + sf.exprOf(kv.Value, u.Elem()) + ")"
			}
			return out, true
		}
	case *ast.CallExpr:
		if sf.cloneCall(e) {
			elem := false
			switch u := t.info.Types[e.Args[0]].Type.Underlying().(type) {
			case *types.Slice:
				elem = sysHasRef(u.Elem())
			case *types.Map:
				elem = sysHasRef(u.Elem())
			}
			if elem {
				sf.errorf(e, "slices.Clone or maps.Clone of elements with a slice or a map in them (Go copies each element as it is, so both places have the memory of the element, and the model has two values)")
			}
			return sf.expr(e.Args[0]), true
		}
		id, ok := ast.Unparen(e.Fun).(*ast.Ident)
		if !ok {
			return "", false
		}
		b, ok := t.info.Uses[id].(*types.Builtin)
		if !ok {
			return "", false
		}
		switch b.Name() {
		case "len":
			if at := t.info.Types[e.Args[0]].Type; sysVal(at) && sf.kind(at) != "chan" {
				if _, isString := at.Underlying().(*types.Basic); !isString {
					return "(.len " + sf.expr(e.Args[0]) + ")", true
				}
			}
		case "make":
			ty := t.info.Types[e].Type
			if !sysVal(ty) {
				return "", false
			}
			switch u := ty.Underlying().(type) {
			case *types.Map:
				return ".nil", true
			case *types.Slice:
				// make([]T, n) has n zero values; the capacity is not in the model.
				n := int64(0)
				if len(e.Args) >= 2 {
					v := t.info.Types[e.Args[1]].Value
					if v == nil {
						sf.errorf(e, "a slice length that is not a constant")
						return "(.lit 0)", true
					}
					n, _ = constant.Int64Val(v)
				}
				out, z := ".nil", sf.zero(u.Elem())
				for i := int64(0); i < n; i++ {
					out = "(.snoc " + out + " " + z + ")"
				}
				return out, true
			}
		case "append":
			if e.Ellipsis.IsValid() || !sysVal(t.info.Types[e].Type) {
				sf.errorf(e, "append of a slice to a slice (append(a, b...))")
				return "(.lit 0)", true
			}
			elem := t.info.Types[e].Type.Underlying().(*types.Slice).Elem()
			out := sf.expr(e.Args[0])
			for _, a := range e.Args[1:] {
				out = "(.snoc " + out + " " + sf.exprOf(a, elem) + ")"
			}
			return out, true
		}
	case *ast.IndexExpr:
		xt := t.info.Types[e.X].Type
		if xt == nil || !sysVal(xt) {
			return "", false
		}
		x := sf.expr(e.X)
		switch u := xt.Underlying().(type) {
		case *types.Map:
			return "(.mapGet " + x + " " + sf.expr(e.Index) + " " + sf.zero(u.Elem()) + ")", true
		case *types.Slice, *types.Array:
			i := sf.expr(e.Index)
			sf.indexCheck(e, i)(x)
			return "(.index " + x + " " + i + ")", true
		}
	case *ast.SliceExpr:
		xt := t.info.Types[e.X].Type
		if _, ok := xt.Underlying().(*types.Slice); !ok || !sysVal(xt) || e.Slice3 {
			return "", false
		}
		x := sf.expr(e.X)
		lo, hi := "(.lit 0)", "(.len "+x+")"
		if e.Low != nil {
			lo = sf.expr(e.Low)
		}
		if e.High != nil {
			hi = sf.expr(e.High)
		}
		// Go permits a[lo:hi] up to the capacity. The model has no
		// capacity, and panics past the length.
		sf.check(e, fmt.Sprintf("(.mul (.le (.lit 0) %s) (.mul (.le %s %s) (.le %s (.len %s))))", lo, lo, hi, hi, x))
		return "(.slice " + x + " " + lo + " " + hi + ")", true
	case *ast.SelectorExpr:
		// A field of a struct value.
		xt, ok := t.info.Types[e.X]
		if !ok || xt.Type == nil {
			return "", false
		}
		st, ok := xt.Type.Underlying().(*types.Struct)
		if !ok || !sysVal(xt.Type) {
			return "", false
		}
		for k := 0; k < st.NumFields(); k++ {
			if st.Field(k).Name() == e.Sel.Name {
				return fmt.Sprintf("(.index %s (.lit %d))", sf.expr(e.X), k), true
			}
		}
	}
	return "", false
}

// exprOf translates an expression that gets the type ty: nil is the nil of
// that type.
func (sf *sysFunc) exprOf(e ast.Expr, ty types.Type) string {
	if sf.t.info.Types[e].IsNil() {
		return sf.nilOf(ty, e)
	}
	return sf.expr(e)
}

// recvZero gives the zero value to the variable of a receive from a closed
// channel, for a type whose zero value is not the integer 0.
func (sf *sysFunc) recvZero(ch ast.Expr, dst, ok int, at ast.Node) {
	c, isChan := sf.t.info.Types[ch].Type.Underlying().(*types.Chan)
	if !isChan {
		return
	}
	z := sf.zero(c.Elem())
	if z == "(.lit 0)" {
		return
	}
	end := sf.newLabel()
	sf.jz(at, fmt.Sprintf("(.not (.var %d))", ok), end)
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, z))
	sf.setLabel(end)
}

// targets gives the places of the targets of an assignment to more than one
// variable: nil for an identifier. As in Go, the indexes and the pointers have
// the values of before the assignment (issue #992): they go to new locals here.
//
// The model writes a part of a slice or a map to the variable that holds it.
// So a target that is in a slice or a map that an earlier target replaces is
// an error: Go writes the old one (xs, xs[0] = ys, 1).
func (sf *sysFunc) targets(lhs []ast.Expr, at ast.Node) []*place {
	places := make([]*place, len(lhs))
	sf.freeze = true
	for i, l := range lhs {
		if _, isIdent := ast.Unparen(l).(*ast.Ident); isIdent {
			continue
		}
		p, ok := sf.placeOf(l)
		if !ok {
			continue
		}
		if p.addr != "" {
			tmp := sf.tmp()
			sf.emit(l, fmt.Sprintf(".assign %d %s", tmp, p.addr))
			p.addr = fmt.Sprintf("(.var %d)", tmp)
		}
		places[i] = &p
	}
	sf.freeze = false
	for j, p := range places {
		last := -1 // the last step into a slice or a map
		if p != nil {
			for k, step := range p.steps {
				if step.ref {
					last = k
				}
			}
		}
		if last < 0 {
			continue
		}
		for i, l := range lhs[:j] {
			if sf.replaces(l, places[i], p, last) {
				sf.errorf(at, "an assignment that replaces a slice or a map and also writes a part of it (Go writes the part of the old one: write the part first, in a statement of its own)")
				return places
			}
		}
	}
	return places
}

// replaces says that a write to the target l, with the place w, can give a new
// value to a variable or a part that holds the slice or the map of step last
// of p.
func (sf *sysFunc) replaces(l ast.Expr, w, p *place, last int) bool {
	if w == nil {
		id, ok := ast.Unparen(l).(*ast.Ident)
		return ok && p.obj != nil && sf.obj(id) == p.obj
	}
	if !sysHasRef(sf.t.info.TypeOf(l)) || len(w.steps) > last {
		return false
	}
	// Two fields can be the same one, through two pointers.
	return w.obj == p.obj
}

// dsts is dst for the targets of a call, a receive or a map lookup with more
// than one result: Go assigns them from left to right, after the call.
func (sf *sysFunc) dsts(lhs []ast.Expr, at ast.Node) ([]int, func()) {
	var slots []int
	var flush []func()
	places := sf.targets(lhs, at)
	parts := false
	for _, p := range places {
		parts = parts || p != nil
	}
	for i, l := range lhs {
		if p := places[i]; p != nil {
			tmp := sf.tmp()
			slots = append(slots, tmp)
			flush = append(flush, func() { sf.write(p, fmt.Sprintf("(.var %d)", tmp), at) })
			continue
		}
		slot, f := sf.dst(l, at)
		if parts {
			// The write of the variable comes in its turn.
			tmp, to, then := sf.tmp(), slot, f
			slot = tmp
			f = func() {
				sf.emit(at, fmt.Sprintf(".assign %d (.var %d)", to, tmp))
				then()
			}
		}
		slots, flush = append(slots, slot), append(flush, f)
	}
	return slots, func() {
		for _, f := range flush {
			f()
		}
	}
}

// write gives the value v to a place.
func (sf *sysFunc) write(p *place, v string, at ast.Node) {
	if len(p.steps) == 0 {
		sf.emit(at, fmt.Sprintf(".store %s %s false", p.addr, v))
		return
	}
	sf.writePlace(*p, sf.rootValue(*p, at), func(string) string { return v }, at)
}
