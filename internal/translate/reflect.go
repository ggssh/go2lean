package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"github.com/kitproj/go2lean/internal/reflectmeta"
)

// Read-only reflect observations (issues #618, #620 and #791).
// A Value records type identity and carries snapshots of represented scalar
// payloads. The Type and Kind operations also accept metadata-only values.
// StructTag.Get and Lookup operate on tag strings independently of these models.

// reflectBasic are the Go basic types that Reflect.Ty has, by the name
// of the Lean constructor. byte and rune are aliases of uint8 and int32 in
// go/types, so they need no case.
var reflectBasic = map[types.BasicKind]string{
	types.Bool: "bool", types.Int: "int", types.Int8: "int8", types.Int16: "int16",
	types.Int32: "int32", types.Int64: "int64", types.Uint: "uint", types.Uint8: "uint8",
	types.Uint16: "uint16", types.Uint32: "uint32", types.Uint64: "uint64",
	types.Uintptr: "uintptr", types.Float32: "float32", types.Float64: "float64",
	types.String: "string",
}

// reflectMethods maps supported reflect methods to their Lean models.
var reflectMethods = map[string]string{
	"Value.IsValid":    "Std.reflectValueIsValid",
	"Value.Kind":       "Std.reflectValueKind",
	"Value.Type":       "Std.reflectValueType",
	"Value.Bool":       "Std.reflectValueBool",
	"Value.Int":        "Std.reflectValueInt",
	"Value.Uint":       "Std.reflectValueUint",
	"Value.String":     "Std.reflectValueString",
	"Type.Kind":        "Std.reflectTypeKind",
	"Type.Elem":        "Std.reflectTypeElem",
	"Type.Key":         "Std.reflectTypeKey",
	"Type.Len":         "Std.reflectTypeLen",
	"Type.Name":        "Std.reflectTypeName",
	"Type.String":      "Std.reflectTypeString",
	"Type.PkgPath":     "Std.reflectTypePkgPath",
	"Kind.String":      "Std.reflectKindString",
	"StructTag.Get":    "Std.reflectStructTagGet",
	"StructTag.Lookup": "Std.reflectStructTagLookup",
}

// reflectNamed gives the name of a supported named reflect type, or "".
func reflectNamed(ty types.Type) string {
	if ty == nil {
		return ""
	}
	path, name, ptr := sysNamed(ty)
	if path != "reflect" || ptr {
		return ""
	}
	switch name {
	case "Value", "Type", "Kind", "StructTag":
		return name
	}
	return ""
}

// reflectTag gives the Lean term of Reflect.Ty for a Go type, or the reason
// that the model has none.
func reflectTag(ty types.Type) (string, string) {
	ty = types.Unalias(ty)
	if _, ok := ty.Underlying().(*types.Interface); ok {
		return "", "an operand of interface type " + ty.String() + " (its dynamic type is not known to the translator)"
	}
	if n, ok := ty.(*types.Named); ok {
		return "", "the defined type " + n.String() + " (the model of reflect supports predeclared types and their unnamed composites, and a direct pointer to a package-scope non-generic named struct or interface of a library package)"
	}
	switch u := ty.(type) {
	case *types.Basic:
		if s, ok := reflectBasic[u.Kind()]; ok {
			return "." + s, ""
		}
		return "", "the type " + u.String() + " (the model of reflect has no complex numbers or unsafe.Pointer)"
	case *types.Pointer:
		e, why := reflectTag(u.Elem())
		if why != "" {
			return "", why
		}
		return "(.ptr " + e + ")", ""
	case *types.Slice:
		e, why := reflectTag(u.Elem())
		if why != "" {
			return "", why
		}
		return "(.slice " + e + ")", ""
	case *types.Array:
		e, why := reflectTag(u.Elem())
		if why != "" {
			return "", why
		}
		return fmt.Sprintf("(.array %d %s)", u.Len(), e), ""
	case *types.Map:
		k, why := reflectTag(u.Key())
		if why != "" {
			return "", why
		}
		e, why := reflectTag(u.Elem())
		if why != "" {
			return "", why
		}
		return "(.map " + k + " " + e + ")", ""
	case *types.Interface:
		return "", "an operand of interface type " + ty.String() + " (its dynamic type is not known to the translator)"
	case *types.TypeParam:
		return "", "an operand of type parameter type " + ty.String() + " (its dynamic type is not known to the translator)"
	case *types.Chan:
		return "", "a channel (the model of reflect has no kind Chan)"
	case *types.Signature:
		return "", "a function (the model of reflect has no kind Func)"
	case *types.Struct:
		return "", "a struct (the model of reflect has no unnamed struct descriptor, fields or tags)"
	}
	return "", "the type " + ty.String()
}

// reflectOperandTag allows a named struct or interface behind a concrete
// pointer. The interface's methods and a struct's fields do not participate
// in nominal type identity.
func (t *translator) reflectOperandTag(ty types.Type) (string, string) {
	if n, ok := reflectmeta.NamedPointer(ty); ok {
		tag, why := t.reflectNamedTag(n)
		if why != "" {
			return "", why
		}
		return "(.ptr " + tag + ")", ""
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok {
		if b, ok := n.Underlying().(*types.Basic); ok && scalarSnapshotKind(b) != "" {
			obj := n.Obj()
			pkg := obj.Pkg()
			if pkg != nil && pkg.Name() != "main" && pkg.Scope().Lookup(obj.Name()) == obj && n.TypeArgs().Len() == 0 && n.TypeParams().Len() == 0 {
				return t.reflectNamedTag(n)
			}
		}
	}
	return reflectTag(ty)
}

func (t *translator) reflectNamedTag(n *types.Named) (string, string) {
	obj := n.Obj()
	pkg := obj.Pkg()
	path := pkg.Path()
	if pkg == t.pkg {
		// checkTypes uses the short package name. The nominal descriptor
		// needs the import path used by the Go build.
		if t.opts.sourcePkgPath == "" || t.opts.Lib {
			return "", "a named type without a verified runtime package path"
		}
		path = t.opts.sourcePkgPath
	}
	identity := " " + stringLit(path) + " " + stringLit(obj.Name()) + " " + stringLit(pkg.Name()+"."+obj.Name())
	switch u := n.Underlying().(type) {
	case *types.Basic:
		return "(.namedScalar" + identity + " ." + reflectBasic[u.Kind()] + ")", ""
	case *types.Interface:
		return "(.namedInterface" + identity + ")", ""
	default:
		return "(.namedStruct" + identity + ")", ""
	}
}

func (t *translator) reflectStaticTypeTag(desc *reflectmeta.StaticType) (string, string) {
	switch ty := desc.Type.(type) {
	case *types.Named:
		return t.reflectNamedTag(ty)
	case *types.Basic:
		return "." + reflectBasic[ty.Kind()], ""
	case *types.Interface:
		return ".emptyInterface", ""
	}
	elem, why := t.reflectStaticTypeTag(desc.Elem)
	if why != "" {
		return "", why
	}
	switch ty := desc.Type.(type) {
	case *types.Pointer:
		return "(.ptr " + elem + ")", ""
	case *types.Slice:
		return "(.slice " + elem + ")", ""
	case *types.Array:
		return fmt.Sprintf("(.array %d %s)", ty.Len(), elem), ""
	default:
		key, why := t.reflectStaticTypeTag(desc.Key)
		if why != "" {
			return "", why
		}
		return "(.map " + key + " " + elem + ")", ""
	}
}

func (t *translator) reflectTypeOfTag(operand ast.Expr, ty types.Type) (string, string) {
	if desc := reflectmeta.ClosedTypeOf(t.info, operand); desc != nil {
		return t.reflectStaticTypeTag(desc)
	}
	return t.reflectOperandTag(ty)
}

// reflectCall translates a call of reflect to a GoM term. It gives ok false
// if c is not a call of reflect.
func (f *funcCtx) reflectCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || fn.Pkg().Path() != "reflect" {
		return "", false
	}
	sig := fn.Type().(*types.Signature)
	if sig.Recv() == nil {
		switch fn.Name() {
		case "ValueOf", "TypeOf":
			if len(c.Args) != 1 {
				return t.unsupported(c, "reflect."+fn.Name()+" of a multi-value call"), true
			}
			if fn.Name() == "ValueOf" {
				if term, ok := f.reflectScalarSnapshot(c.Args[0]); ok {
					return term, true
				}
			}
			return "Std.reflect" + fn.Name() + " " + atom(f.reflectOperand(c, c.Args[0])), true
		}
		return t.unsupported(c, "reflect."+fn.Name()+" (go2lean has only the type metadata of reflect: ValueOf, TypeOf, Value.IsValid, Kind and Type, Type.Kind, Elem, Key, Len, Name, String and PkgPath, and Kind.String)"), true
	}
	recv := reflectNamed(sig.Recv().Type())
	if recv == "" {
		return "", false
	}
	key := recv + "." + fn.Name()
	lean, ok := reflectMethods[key]
	if !ok {
		why := "the model of a reflect.Value supports metadata and copied scalar getters"
		switch recv {
		case "Type":
			why = "the model of a reflect.Type has only the kind, element, key, length, name, string and package path of supported types"
		case "Kind":
			why = "the model of a reflect.Kind has only String"
		}
		return t.unsupported(c, "reflect."+key+" ("+why+")"), true
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || t.info.Selections[sel] == nil || t.info.Selections[sel].Kind() != types.MethodVal || len(t.info.Selections[sel].Index()) != 1 {
		return t.unsupported(c, "reflect."+key+" called other than as x."+fn.Name()+"()"), true
	}
	if recv == "StructTag" {
		return lean + " " + atom(f.valueRecv(sel)) + f.callArgs(c, sig, nil), true
	}
	return lean + " " + atom(f.valueRecv(sel)), true
}

// scalarSnapshotKind selects values that have a lossless representation
// independent of their Go type identity. Float observations are separate.
func scalarSnapshotKind(b *types.Basic) string {
	if b.Info()&types.IsUntyped != 0 {
		return ""
	}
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

// The constructor receives the entire evaluated scalar. Narrow signed and
// unsigned integer kinds widen exactly as Go's Value.Int and Value.Uint do.
func (f *funcCtx) reflectScalarSnapshot(a ast.Expr) (string, bool) {
	t := f.t
	a = reflectmeta.ConcreteOperand(t.info, a)
	ty := types.Default(t.info.TypeOf(a))
	if ty == nil {
		return "", false
	}
	b, ok := ty.Underlying().(*types.Basic)
	if !ok {
		return "", false
	}
	kind := scalarSnapshotKind(b)
	if kind == "" {
		return "", false
	}
	tag, why := t.reflectOperandTag(ty)
	if why != "" {
		return "", false
	}
	v := atom(f.valueAs(a, ty))
	switch b.Kind() {
	case types.Int8, types.Int16, types.Int32:
		v = "((" + v + " : " + t.leanType(b, a) + ").toInt64)"
	case types.Uint8, types.Uint16, types.Uint32:
		v = "((" + v + " : " + t.leanType(b, a) + ").toUInt64)"
	}
	return "Std.reflectValueOf" + kind + " (" + tag + " : Go2Lean.Reflect.Ty) " + v, true
}

// reflectOperand gives the Option Reflect.Ty of the operand of ValueOf or
// TypeOf. Go evaluates the operand, with its effects and panics, and then
// gives its dynamic type: the type of the operand itself unless it is an
// interface. An untyped nil is the nil interface.
func (f *funcCtx) reflectOperand(c *ast.CallExpr, a ast.Expr) string {
	t := f.t
	a = reflectmeta.ConcreteOperand(t.info, a)
	if isNil(t.info, a) {
		return "none"
	}
	tv := t.info.Types[a]
	if tv.Type == nil {
		return t.unsupported(a, "this operand of reflect")
	}
	ty := tv.Type
	if b, ok := ty.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
		ty = types.Default(ty)
	}
	name := t.callee(c).Name()
	typeOf := name == "TypeOf"
	var tag, why string
	if typeOf {
		tag, why = t.reflectTypeOfTag(a, ty)
	} else {
		tag, why = t.reflectOperandTag(ty)
	}
	if why != "" {
		return t.unsupported(a, "reflect."+name+" of "+why)
	}
	tag = "(some (" + tag + " : Go2Lean.Reflect.Ty))"
	if reflectmeta.InertOperand(t.info, a) || typeOf && reflectmeta.InertTypeOperand(t.info, a) {
		// No observed value, effect or panic is lost. In particular the
		// model may have no nil slice or no value of the pointed-to type.
		return tag
	}
	// The operand is still evaluated: it can panic, or call a function.
	v := f.value(a)
	if strings.Contains(v, "←") {
		return "((fun _ => " + tag + ") " + atom(v) + ")"
	}
	return tag
}

// reflectInitializer emits a pure type descriptor for an immutable global.
// Only an inert input and an Elem proved safe by the pointer's type qualify.
func (t *translator) reflectInitializer(obj types.Object, e ast.Expr) (string, bool) {
	if obj.Exported() || !reflectmeta.IsType(obj.Type()) {
		return "", false
	}
	c, elem := reflectmeta.Initializer(t.info, obj.Pkg(), e)
	if c == nil {
		return "", false
	}
	a := reflectmeta.ConcreteOperand(t.info, c.Args[0])
	if isNil(t.info, a) {
		return "none", true
	}
	tag, why := t.reflectTypeOfTag(a, types.Default(t.info.TypeOf(a)))
	if why != "" {
		return "", false
	}
	tag = "(" + tag + " : Go2Lean.Reflect.Ty)"
	if elem {
		return "Go2Lean.Reflect.Ty.element " + tag, true
	}
	return "some " + tag, true
}

// reflectCompare translates == and != of two reflect.Types, or of a Type and
// nil. It gives ok false if neither operand is a reflect.Type or a
// reflect.Value. Type identity is structural equality of Reflect.Ty on the
// types that the model has (unnamed composites of predeclared types).
func (f *funcCtx) reflectCompare(e *ast.BinaryExpr) (val, bool) {
	t := f.t
	xt, yt := t.info.Types[e.X].Type, t.info.Types[e.Y].Type
	xr, yr := reflectNamed(xt), reflectNamed(yt)
	if holdsReflectValue(xt) || holdsReflectValue(yt) {
		return val{s: t.unsupported(e, "comparison of reflect.Values (Go compares the values that they hold, and the model of a reflect.Value does not preserve its Go identity)")}, true
	}
	if xr != "Type" && yr != "Type" {
		return val{}, false
	}
	operand := func(x ast.Expr, r string) string {
		if isNil(t.info, x) {
			return "(none : Option Go2Lean.Reflect.Ty)"
		}
		if r != "Type" {
			return t.unsupported(x, "comparison of a reflect.Type with a value of another type (an interface that can hold another dynamic type)")
		}
		return f.value(x)
	}
	x, y := operand(e.X, xr), operand(e.Y, yr)
	switch e.Op {
	case token.EQL:
		return val{s: "(" + atom(x) + " = " + atom(y) + ")", prop: true}, true
	case token.NEQ:
		return val{s: "(" + atom(x) + " ≠ " + atom(y) + ")", prop: true}, true
	}
	return val{s: t.unsupported(e, "this comparison of reflect.Types")}, true
}

// holdsReflect tells if a type has a reflect.Type or a reflect.Value in it.
func holdsReflect(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	if r := reflectNamed(ty); r == "Type" || r == "Value" {
		return true
	}
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect" {
		return false // reflect.Kind, reflect.StructTag or an unmodelled type
	}
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return holdsReflect(u.Elem(), seen)
	case *types.Slice:
		return holdsReflect(u.Elem(), seen)
	case *types.Array:
		return holdsReflect(u.Elem(), seen)
	case *types.Map:
		return holdsReflect(u.Key(), seen) || holdsReflect(u.Elem(), seen)
	case *types.Chan:
		return holdsReflect(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsReflect(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		for _, tup := range []*types.Tuple{u.Params(), u.Results()} {
			for i := 0; i < tup.Len(); i++ {
				if holdsReflect(tup.At(i).Type(), seen) {
					return true
				}
			}
		}
	}
	return false
}

// reflectInputReason is the reason that a reflect.Type or a reflect.Value
// cannot come from outside the code that go2lean translates. A contract
// proved for every Reflect.Ty says nothing about unrepresented Go types.
const reflectInputReason = " (a caller can pass a Type or Value outside the represented metadata: make the Type or the Value in the function with reflect.TypeOf or reflect.ValueOf)"

// A parameter holding metadata is permitted only on a private function
// whose callers are direct calls in the checked package. A function value
// could be stored or passed to Go code outside that boundary.
func (t *translator) checkReflectParams(fd *ast.FuncDecl, sig *types.Signature, ps []*types.Var) {
	if !fd.Name.IsExported() && sig.Recv() == nil {
		for _, p := range ps {
			if holdsReflect(p.Type(), map[types.Type]bool{}) {
				if !t.reflectDirectCallsOnly(t.funcObj(fd)) {
					t.unsupported(fd, "a reflection helper used as a function value"+reflectInputReason)
				}
				break
			}
		}
		return
	}

	for _, p := range ps {
		if holdsReflect(p.Type(), map[types.Type]bool{}) {
			t.unsupported(fd, "the parameter "+p.Name()+" of type "+types.TypeString(p.Type(), t.qualifier)+" of an exported function or a method"+reflectInputReason)
		}
	}
	for i := 0; i < sig.Results().Len(); i++ {
		r := sig.Results().At(i).Type()
		if holdsReflectFunc(r, map[types.Type]bool{}) {
			t.unsupported(fd, "the result of type "+types.TypeString(r, t.qualifier)+" of an exported function or a method, a function or a callback with a reflect.Type or a reflect.Value in it"+reflectInputReason)
		}
	}
}

// Compare typed identifier uses with the identifiers serving as call heads.
// This includes unreachable source, which can execute in Go. Generic
// instantiations remain outside this first closed boundary.
func (t *translator) reflectDirectCallsOnly(fn *types.Func) bool {
	for _, file := range t.files {
		direct := map[*ast.Ident]bool{}
		for n := range ast.Preorder(file) {
			if call, ok := n.(*ast.CallExpr); ok {
				if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
					direct[id] = true
				}
			}
		}
		for n := range ast.Preorder(file) {
			if id, ok := n.(*ast.Ident); ok && !direct[id] {
				if use, ok := t.info.Uses[id].(*types.Func); ok && use.Origin() == fn.Origin() {
					return false
				}
			}
		}
	}
	return true
}

// holdsReflectFunc tells if a type has a function type in it that has a
// reflect.Type or a reflect.Value in it.
func holdsReflectFunc(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Signature:
		return holdsReflect(u, map[types.Type]bool{})
	case *types.Pointer:
		return holdsReflectFunc(u.Elem(), seen)
	case *types.Slice:
		return holdsReflectFunc(u.Elem(), seen)
	case *types.Array:
		return holdsReflectFunc(u.Elem(), seen)
	case *types.Map:
		return holdsReflectFunc(u.Key(), seen) || holdsReflectFunc(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsReflectFunc(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// holdsReflectValue tells if a comparable type is or has a reflect.Value
// in it: Go compares the values that it holds.
func holdsReflectValue(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if reflectNamed(ty) == "Value" {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return holdsReflectValue(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsReflectValue(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// checkReflectSwitch rejects a switch on a reflect.Value (or a value with one
// in it), and a case of a switch on a reflect.Type that is not a Type or nil.
func (f *funcCtx) checkReflectSwitch(s *ast.SwitchStmt) {
	t := f.t
	tt := t.info.Types[s.Tag].Type
	if holdsReflectValue(tt) {
		t.unsupported(s.Tag, "a switch on reflect.Values (Go compares the values that they hold, and the model of a reflect.Value does not preserve its Go identity)")
		return
	}
	if reflectNamed(tt) != "Type" {
		return
	}
	for _, c := range s.Body.List {
		for _, e := range c.(*ast.CaseClause).List {
			if !isNil(t.info, e) && reflectNamed(t.info.Types[e].Type) != "Type" {
				t.unsupported(e, "a case of a switch on a reflect.Type with a value of another type (an interface that can hold another dynamic type)")
			}
		}
	}
}
