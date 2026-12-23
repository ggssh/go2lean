package diff

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"strconv"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// literal reads the Go literal src as a value of type t, for go2lean refute.
// The literal is type-checked in the scope of a file of the package pkg, so it
// can name the types and constants of the package (Span{Lo: 1}, Kind(3),
// MaxLen), and those of the packages that the file imports (inventory.Item).
func literal(pkg *types.Package, src string, t types.Type) (value, error) {
	return (&litConv{}).read(pkg, src, t)
}

// undefinedName tells if err says that a name is not declared.
func undefinedName(err error) bool {
	te, ok := err.(types.Error)
	return ok && strings.HasPrefix(te.Msg, "undefined: ")
}

// check parses and type-checks src in the scope of pkg, as a value of type t
// if t is not nil. The names of the
// cells of the heap (see declare) are nil for the checker, and c.refs
// remembers where they were.
func (c *litConv) check(pkg *types.Package, src string, t types.Type) (ast.Expr, error) {
	e, err := parser.ParseExpr(src)
	if err != nil {
		return nil, fmt.Errorf("%s is not a Go expression: %v", src, err)
	}
	c.refs = map[*ast.Ident]string{}
	if len(c.names) > 0 {
		e = c.rewrite(e)
	}
	// The scope of each file has the names of its imports (inventory.Item,
	// issue #146), which two files can give to two packages: first the file
	// of the function (c.at), then the package alone (it can have no files,
	// in a test), then the other files. The first one that gives a value of
	// type t decides. If there is none, the first one that knows the names
	// does: its value, which has another type, or its error.
	poss := []token.Pos{token.NoPos}
	for i := 0; i < pkg.Scope().NumChildren(); i++ {
		if fs := pkg.Scope().Child(i); fs.Contains(c.at) {
			poss = append([]token.Pos{fs.Pos()}, poss...)
		} else {
			poss = append(poss, fs.Pos())
		}
	}
	var info *types.Info
	err = nil
	for _, pos := range poss {
		fi := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}}
		if ferr := types.CheckExpr(token.NewFileSet(), pkg, pos, e, fi); ferr != nil {
			if err == nil || (undefinedName(err) && !undefinedName(ferr)) {
				err = ferr
			}
			continue
		}
		if t == nil || assignable(fi.Types[ast.Unparen(e)], t) {
			info = fi
			break
		}
		if info == nil && (err == nil || undefinedName(err)) {
			info = fi
		}
	}
	if info == nil {
		if te, ok := err.(types.Error); ok {
			err = errors.New(te.Msg)
		}
		return nil, fmt.Errorf("%s: %v", src, err)
	}
	c.info = info
	return e, nil
}

// read reads the literal src as a value of type t.
func (c *litConv) read(pkg *types.Package, src string, t types.Type) (value, error) {
	e, err := c.check(pkg, src, t)
	if err != nil {
		if p, perr := parser.ParseExpr(src); perr == nil {
			err = fmt.Errorf("%v%s", err, quoteHint(p, t))
		}
		return value{}, err
	}
	v, err := c.value(e, t)
	if err != nil {
		return value{}, fmt.Errorf("%s: %v%s", src, err, quoteHint(e, t))
	}
	return v, nil
}

// rewrite replaces the names of cells in the places where a pointer can be
// (the value of a field, an element, the operand of a parenthesis or of &)
// by nil, which has the type of each pointer.
func (c *litConv) rewrite(e ast.Expr) ast.Expr {
	switch x := e.(type) {
	case *ast.Ident:
		if _, ok := c.names[x.Name]; ok {
			n := &ast.Ident{Name: "nil", NamePos: x.NamePos}
			c.refs[n] = x.Name
			return n
		}
	case *ast.ParenExpr:
		x.X = c.rewrite(x.X)
	case *ast.UnaryExpr:
		x.X = c.rewrite(x.X)
	case *ast.CompositeLit:
		for i, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				kv.Value = c.rewrite(kv.Value)
			} else {
				x.Elts[i] = c.rewrite(el)
			}
		}
	}
	return e
}

// declare makes the cell name from the literal src, &T{…} with T marked
// //lean:heap (go2lean refute -cell name=&T{…}). Later cells and arguments
// can name it, so that two pointers are one node: an alias, or a tail that
// two lists share. A cell can point only to the cells declared before it.
func (c *litConv) declare(pkg *types.Package, decl string) error {
	name, src, ok := strings.Cut(decl, "=")
	name = strings.TrimSpace(name)
	if !ok || !token.IsIdentifier(name) || name == "_" {
		return fmt.Errorf("-cell %q: write name=&T{...}", decl)
	}
	if _, dup := c.names[name]; dup {
		return fmt.Errorf("-cell %s is declared twice", name)
	}
	if pkg.Scope().Lookup(name) != nil || types.Universe.Lookup(name) != nil {
		return fmt.Errorf("-cell %s: the name is already used in package %s or in Go; take another", name, pkg.Name())
	}
	e, err := c.check(pkg, src, nil)
	if err != nil {
		return fmt.Errorf("-cell %s: %v", name, err)
	}
	e = ast.Unparen(e)
	tv := c.info.Types[e]
	n := translate.HeapPtrElem(tv.Type)
	if u, isAddr := e.(*ast.UnaryExpr); n == nil || !isAddr || u.Op != token.AND {
		return fmt.Errorf("-cell %s: %s is not &T{...} with T a //lean:heap type", name, strings.TrimSpace(src))
	}
	v, err := c.heapPtr(e, n)
	if err != nil {
		return fmt.Errorf("-cell %s: %v", name, err)
	}
	if c.names == nil {
		c.names = map[string]int{}
	}
	c.names[name] = v.cell
	return nil
}

// heapPtr reads e as a pointer to a marked type n: nil, the name of a cell,
// or &n{…}, which makes a new cell.
func (c *litConv) heapPtr(e ast.Expr, n *types.Named) (value, error) {
	if c.scn == nil {
		return value{}, fmt.Errorf("a pointer to the //lean:heap type %s needs the heap of go2lean refute", n.Obj().Name())
	}
	if why := heapInputWhy(n); why != "" {
		return value{}, fmt.Errorf("go2lean refute cannot make a node of %s: %s", n.Obj().Name(), why)
	}
	e = ast.Unparen(e)
	if id, ok := e.(*ast.Ident); ok {
		if name, ok := c.refs[id]; ok {
			i := c.names[name]
			if got := c.scn.cells[i].typ; got.Obj() != n.Obj() {
				return value{}, fmt.Errorf("%s points to a %s, not a %s", name, got.Obj().Name(), n.Obj().Name())
			}
			return c.scn.ptr(n, i), nil
		}
	}
	if c.info.Types[e].IsNil() {
		return c.scn.ptr(n, -1), nil
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		if cl, ok := ast.Unparen(u.X).(*ast.CompositeLit); ok {
			return c.newCell(cl, n)
		}
	}
	return value{}, fmt.Errorf("%s is not a pointer that go2lean refute can make: write nil, &%s{...}, or the name of a cell (-cell name=&%s{...})", types.ExprString(e), n.Obj().Name(), n.Obj().Name())
}

// newCell makes a cell of type n from the composite literal cl. The cells
// that its fields point to are made first, so a cell points only to earlier
// cells: the graph has no cycle.
func (c *litConv) newCell(cl *ast.CompositeLit, n *types.Named) (value, error) {
	st := cellStruct(n)
	fields := make([]heapField, st.NumFields())
	set := make([]bool, st.NumFields())
	for i, el := range cl.Elts {
		fi := i
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			name := kv.Key.(*ast.Ident).Name
			for j := 0; j < st.NumFields(); j++ {
				if st.Field(j).Name() == name {
					fi = j
				}
			}
			el = kv.Value
		}
		if fi >= len(fields) {
			return value{}, fmt.Errorf("too many values in %s{...}", n.Obj().Name())
		}
		v, err := c.value(el, st.Field(fi).Type())
		if err != nil {
			return value{}, err
		}
		fields[fi], set[fi] = fieldOf(v), true
	}
	for i := range fields {
		if !set[i] {
			z, err := c.zero(st.Field(i).Type())
			if err != nil {
				return value{}, err
			}
			fields[i] = fieldOf(z)
		}
	}
	c.scn.cells = append(c.scn.cells, heapCell{typ: n, fields: fields})
	return c.scn.ptr(n, len(c.scn.cells)-1), nil
}

// fieldOf makes the field of a node from the value of its type.
func fieldOf(v value) heapField {
	if v.ptr {
		return heapField{ptr: true, ref: v.cell}
	}
	if v.ptrSlice {
		return heapField{slice: true, elems: v.cells, val: v}
	}
	return heapField{val: v}
}

// quoteHint reminds that a string literal needs its quotes, which the shell
// takes away unless they are quoted too.
func quoteHint(e ast.Expr, t types.Type) string {
	if b, ok := t.Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
		if _, lit := e.(*ast.BasicLit); lit || isIdent(e) {
			return ` (a string literal has quotes, which the shell keeps in '"..."')`
		}
	}
	return ""
}

func isIdent(e ast.Expr) bool {
	_, ok := e.(*ast.Ident)
	return ok
}

type litConv struct {
	info *types.Info

	// scn is the initial heap that a pointer to a marked type goes into (a
	// refute with pointer arguments), and names the cells that -cell
	// declared, by name. refs are the places in the checked expression where
	// a name stood.
	scn   *heapScenario
	names map[string]int
	refs  map[*ast.Ident]string
	// at is the place of the function that the literal is an argument of: the
	// names of the imports are first those of its file.
	at token.Pos
}

// value converts e to a value of type t: a constant, nil, a composite
// literal of a slice, an array, a map or a struct, or []byte("…").
func (c *litConv) value(e ast.Expr, t types.Type) (value, error) {
	e = ast.Unparen(e)
	tv := c.info.Types[e]
	if !assignable(tv, t) {
		return value{}, fmt.Errorf("%s has type %s, not %s", types.ExprString(e), tv.Type, types.TypeString(t, messageQualifier))
	}
	if n := translate.HeapPtrElem(t); n != nil {
		return c.heapPtr(e, n)
	}
	if tv.Value != nil {
		v, err := c.constant(tv.Value, t)
		if err != nil {
			return value{}, err
		}
		return named(t, v), nil
	}
	if tv.IsNil() {
		switch t.Underlying().(type) {
		case *types.Slice, *types.Map:
			return c.zero(t)
		}
		if isError(t) {
			return nilError, nil
		}
		if _, ok := t.Underlying().(*types.Pointer); ok {
			return c.zero(t)
		}
		return value{}, fmt.Errorf("nil of type %s", types.TypeString(t, messageQualifier))
	}
	switch x := e.(type) {
	case *ast.CompositeLit:
		return c.composite(x, t)
	case *ast.UnaryExpr:
		if p, ok := t.Underlying().(*types.Pointer); ok && x.Op == token.AND {
			if cl, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
				v, err := c.composite(cl, p.Elem())
				if err != nil {
					return value{}, err
				}
				return value{goLit: "&" + v.goLit, leanLit: "(some " + v.leanLit + ")", show: "&" + v.show}, nil
			}
		}
	case *ast.CallExpr:
		// []byte("abc"): a conversion of a string constant.
		if sl, ok := t.Underlying().(*types.Slice); ok && isByte(sl.Elem()) && len(x.Args) == 1 {
			if a := c.info.Types[x.Args[0]]; a.Value != nil && a.Value.Kind() == constant.String {
				return bytesValue(t, constant.StringVal(a.Value)), nil
			}
		}
	}
	return value{}, fmt.Errorf("%s is not a literal that go2lean refute can read (it reads constants, nil, composite literals and []byte(\"...\"))", types.ExprString(e))
}

// assignable tells if the expression with the type and value tv can be a
// value of type t. An untyped constant must have the kind of t; the
// conversion of the constant checks its range.
func assignable(tv types.TypeAndValue, t types.Type) bool {
	if tv.Type == nil {
		return false
	}
	if b, ok := tv.Type.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
		if b.Kind() == types.UntypedNil {
			return true
		}
		u, ok := t.Underlying().(*types.Basic)
		if !ok {
			return false
		}
		switch {
		case b.Info()&types.IsBoolean != 0:
			return u.Info()&types.IsBoolean != 0
		case b.Info()&types.IsString != 0:
			return u.Info()&types.IsString != 0
		default:
			return u.Info()&types.IsNumeric != 0
		}
	}
	return types.AssignableTo(tv.Type, t)
}

// constant converts a constant to a value of the basic type under t.
func (c *litConv) constant(v constant.Value, t types.Type) (value, error) {
	u, ok := t.Underlying().(*types.Basic)
	if !ok {
		return value{}, fmt.Errorf("a constant is not a value of type %s", types.TypeString(t, messageQualifier))
	}
	switch {
	case u.Info()&types.IsBoolean != 0:
		return boolValue(constant.BoolVal(v)), nil
	case u.Info()&types.IsString != 0:
		return stringValue(constant.StringVal(v)), nil
	case u.Info()&types.IsFloat != 0:
		f, _ := constant.Float64Val(constant.ToFloat(v))
		if u.Kind() == types.Float32 {
			f32, _ := constant.Float32Val(constant.ToFloat(v))
			return float32Value(math.Float32bits(f32)), nil
		}
		return float64Value(math.Float64bits(f)), nil
	case u.Info()&types.IsInteger != 0:
		i := constant.ToInt(v)
		if i.Kind() != constant.Int {
			return value{}, fmt.Errorf("%s is not an integer", v)
		}
		bits := map[types.BasicKind]uint{types.Int8: 8, types.Int16: 16, types.Int32: 32, types.Uint8: 8, types.Uint16: 16, types.Uint32: 32}[u.Kind()]
		if bits == 0 {
			bits = 64
		}
		if u.Info()&types.IsUnsigned != 0 {
			n, exact := constant.Uint64Val(i)
			if !exact || n > math.MaxUint64>>(64-bits) {
				return value{}, fmt.Errorf("%s overflows %s", v, u.Name())
			}
			return intValue(u, strconv.FormatUint(n, 10)), nil
		}
		n, exact := constant.Int64Val(i)
		if !exact || n < math.MinInt64>>(64-bits) || n > math.MaxInt64>>(64-bits) {
			return value{}, fmt.Errorf("%s overflows %s", v, u.Name())
		}
		return intValue(u, strconv.FormatInt(n, 10)), nil
	}
	return value{}, fmt.Errorf("go2lean refute cannot read a value of type %s", types.TypeString(t, messageQualifier))
}

// composite converts a composite literal.
func (c *litConv) composite(x *ast.CompositeLit, t types.Type) (value, error) {
	switch u := t.Underlying().(type) {
	case *types.Slice, *types.Array:
		var elem types.Type
		n := -1
		if a, ok := u.(*types.Array); ok {
			elem, n = a.Elem(), int(a.Len())
		} else {
			elem = u.(*types.Slice).Elem()
		}
		var es []value
		for _, el := range x.Elts {
			if _, ok := el.(*ast.KeyValueExpr); ok {
				return value{}, fmt.Errorf("an element with an index (%s): write each element in order", types.ExprString(el))
			}
			v, err := c.value(el, elem)
			if err != nil {
				return value{}, err
			}
			es = append(es, v)
		}
		for len(es) < n {
			z, err := c.zero(elem)
			if err != nil {
				return value{}, err
			}
			es = append(es, z)
		}
		v := sliceValue(t, es)
		if _, isSlice := u.(*types.Slice); isSlice && heapSliceElem(t) != nil {
			v.ptrSlice = true
			for _, e := range es {
				v.cells = append(v.cells, e.cell)
			}
			if v.cells == nil {
				v.cells = []int{}
			}
		}
		return v, nil
	case *types.Map:
		var ks, vs []value
		for _, el := range x.Elts {
			kv := el.(*ast.KeyValueExpr)
			k, err := c.value(kv.Key, u.Key())
			if err != nil {
				return value{}, err
			}
			v, err := c.value(kv.Value, u.Elem())
			if err != nil {
				return value{}, err
			}
			ks, vs = append(ks, k), append(vs, v)
		}
		return mapValue(t, ks, vs), nil
	case *types.Struct:
		fs := make([]value, u.NumFields())
		set := make([]bool, u.NumFields())
		for i, el := range x.Elts {
			fi := i
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				name := kv.Key.(*ast.Ident).Name
				for j := 0; j < u.NumFields(); j++ {
					if u.Field(j).Name() == name {
						fi = j
					}
				}
				el = kv.Value
			}
			v, err := c.value(el, u.Field(fi).Type())
			if err != nil {
				return value{}, err
			}
			fs[fi], set[fi] = v, true
		}
		for i := range fs {
			if !set[i] {
				z, err := c.zero(u.Field(i).Type())
				if err != nil {
					return value{}, err
				}
				fs[i] = z
			}
		}
		return structValue(t, fs), nil
	}
	return value{}, fmt.Errorf("a composite literal of type %s", types.TypeString(t, messageQualifier))
}

// zero is the zero value of type t.
func (c *litConv) zero(t types.Type) (value, error) {
	if n := translate.HeapPtrElem(t); n != nil && c.scn != nil {
		return c.scn.ptr(n, -1), nil
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsBoolean != 0:
			return named(t, boolValue(false)), nil
		case u.Info()&types.IsString != 0:
			return named(t, stringValue("")), nil
		}
		v, err := c.constant(constant.MakeInt64(0), t)
		return named(t, v), err
	case *types.Slice, *types.Array, *types.Struct:
		return c.composite(&ast.CompositeLit{}, t)
	case *types.Map:
		return mapValue(t, nil, nil), nil
	case *types.Pointer:
		return value{goLit: "(" + types.TypeString(t, qualifier) + ")(nil)", leanLit: "(none : Option " + leanType(u.Elem()) + ")", show: "<nil>"}, nil
	}
	if isError(t) {
		return nilError, nil
	}
	return value{}, fmt.Errorf("go2lean refute cannot make the zero value of type %s", types.TypeString(t, messageQualifier))
}
