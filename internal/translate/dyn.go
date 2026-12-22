package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// Values of type any, and type assertions and type switches on any and
// error.
//
// The model of `any` is a closed sum type (`GoAny`, made for each package): a
// case for each basic type, for each struct type of the package that is not
// an error type, for each named type of a basic type, a slice, an array or a
// map, and for an error (`err`). A value of an error type of the package is
// an `err`, as it is for an `error`, so that `x.(error)` and `x.(MyErr)` agree
// for a value that came from an `error`. A nil `any` is `nil`.
//
// A type assertion, and each case of a type switch, is a probe: an Option
// that has the value if the dynamic type is the type of the case.

// isAny tells if a type uses GoAny. driver.Value is a defined empty
// interface, with the same assignments and dynamic values as any.
func isAny(ty types.Type) bool {
	switch ty := types.Unalias(ty).(type) {
	case *types.Interface:
		return ty.Empty()
	case *types.Named:
		path, name, _ := sysNamed(ty)
		return path == "database/sql/driver" && name == "Value"
	}
	return false
}

// anyBasic gives the case of GoAny of a basic type.
var anyBasic = map[types.BasicKind]string{
	types.Bool: "bool", types.Int: "int", types.Int8: "int8", types.Int16: "int16",
	types.Int32: "int32", types.Int64: "int64", types.Uint: "uint", types.Uint8: "uint8",
	types.Uint16: "uint16", types.Uint32: "uint32", types.Uint64: "uint64",
	types.Uintptr: "uintptr", types.String: "string",
}

// anyBasicOrder is the order of the cases of GoAny of the basic types.
var anyBasicOrder = []types.BasicKind{types.Bool, types.Int, types.Int8, types.Int16, types.Int32,
	types.Int64, types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr, types.String}

// anyCtor gives the case of GoAny for the dynamic type ty, and false if the
// model has none.
func (t *translator) anyCtor(ty types.Type) (string, bool) {
	ty = types.Unalias(ty)
	switch ty := ty.(type) {
	case *types.Basic:
		if ty.Info()&types.IsUntyped != 0 {
			ty = types.Default(ty).(*types.Basic)
		}
		c, ok := anyBasic[ty.Kind()]
		return c, ok
	case *types.Named:
		if ty.Obj().Pkg() != t.pkg || ty.TypeParams().Len() > 0 {
			return "", false
		}
		if plainNamed(ty) {
			if _, ok := ty.Underlying().(*types.Signature); ok {
				return "", false // a function value: GoAny has no case for it
			}
			if types.Implements(ty, errorIface()) {
				// In Go x.(error) finds it; the model has no error of it.
				return "", false
			}
			return leanName(ty.Obj().Name()), true
		}
		if _, ok := ty.Underlying().(*types.Struct); ok {
			if t.errTypeOf(ty) != nil && types.Implements(ty, errorIface()) {
				return "", false // an error type: the case err
			}
			return leanName(ty.Obj().Name()), true
		}
	}
	return "", false
}

func errorIface() *types.Interface {
	return types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
}

// anyCases gives the cases of GoAny that have a value: the basic types, the
// named types and the struct types of the package.
func (t *translator) anyCases(structs []*types.TypeName, named []*types.TypeName) []AnyCase {
	var out []AnyCase
	for _, k := range anyBasicOrder {
		out = append(out, AnyCase{anyBasic[k], types.Typ[k]})
	}
	for _, tn := range append(append([]*types.TypeName{}, named...), structs...) {
		if c, ok := t.anyCtor(tn.Type()); ok {
			out = append(out, AnyCase{c, tn.Type()})
		}
	}
	return out
}

// anyDecl gives the declaration of GoAny, if the package uses `any`.
func (t *translator) anyDecl(structs []*types.TypeName, named []*types.TypeName) string {
	if !t.usesAny {
		return ""
	}
	var b strings.Builder
	b.WriteString("\n/-- `any`: the dynamic types that go2lean knows: the basic types, the struct types and\nthe named types of the package, and an error. -/\n")
	b.WriteString("inductive GoAny where\n  | nil\n")
	for _, c := range t.anyCases(structs, named) {
		fmt.Fprintf(&b, "  | %s (v : %s)\n", c.Ctor, t.leanType(c.Type, nil))
	}
	b.WriteString("  | err (v : Go2Lean.Err)\n  deriving Inhabited\n")
	b.WriteString("\n@[simp, go_simp] def GoAny.isNil : GoAny → Bool\n  | .nil => true\n  | _ => false\n")
	b.WriteString("\n/-- An `error` as an `any`: a nil error is a nil `any`. -/\n@[simp, go_simp] def GoAny.ofError : Option Go2Lean.Err → GoAny\n  | none => .nil\n  | some e => .err e\n")
	b.WriteString("\n/-- The error that an `any` holds, if its dynamic type implements `error`. -/\n@[simp, go_simp] def GoAny.toError : GoAny → Option Go2Lean.Err\n  | .err e => some e\n  | _ => none\n")
	return b.String()
}

// toAny translates a value that is converted to any.
func (f *funcCtx) toAny(e ast.Expr) string {
	t := f.t
	t.usesAny = true
	tv := t.info.Types[e]
	from := tv.Type
	switch {
	case isNil(t.info, e):
		return "GoAny.nil"
	case from == nil:
		return t.unsupported(e, "this value as an any")
	case isAny(from):
		return f.value(e)
	case isError(from):
		return "(GoAny.ofError " + f.value(e) + ")"
	}
	if ref, ok := t.errRefOf(from); ok && ref.tn != nil {
		return "(GoAny.ofError " + f.toError(e, from) + ")"
	}
	if c, ok := t.anyCtor(from); ok {
		return "(GoAny." + c + " " + atom(f.value(e)) + ")"
	}
	return t.unsupported(e, "a value of type "+types.TypeString(from, t.qualifier)+" as an any (go2lean has basic types, errors, structs of the package, and named types of the package that are not functions and have no Error method)")
}

// A probe is the test of a type assertion or a case of a type switch: the Lean
// term of type Option V that is some if the dynamic type is the asserted
// type. If wrap, the value of the Go expression is some v (a pointer or an
// error), and not v.
type probe struct {
	s    string
	wrap bool
	ok   bool
	// opaque: the target is an interface that the model has no type for
	// (fmt.Stringer): the probe is some x, and the value must not be used.
	opaque bool
}

// probeOf gives the probe for x.(T), where x has type any or error.
func (f *funcCtx) probeOf(at ast.Node, x string, subject, target types.Type) probe {
	t := f.t
	target = types.Unalias(target)
	switch {
	case isAny(subject):
		if isAny(target) {
			return probe{s: fmt.Sprintf("(match %s with | .nil => none | v => some v)", x), ok: true}
		}
		if isError(target) {
			return probe{s: "(GoAny.toError " + x + ")", wrap: true, ok: true}
		}
		if ref, ok := t.errRefOf(target); ok && ref.tn != nil {
			if !t.checkErrType(ref.tn, at) {
				return probe{}
			}
			return probe{s: fmt.Sprintf("(match %s with | .err e => %s %v e | _ => none)", x, ref.typedCall("Err.asType"), ref.ptr),
				wrap: ref.ptr, ok: true}
		}
		if c, ok := t.anyCtor(target); ok {
			return probe{s: fmt.Sprintf("(match %s with | .%s v => some v | _ => none)", x, c), ok: true}
		}
		if iface, ok := target.Underlying().(*types.Interface); ok {
			return f.ifaceProbe(at, x, target, iface)
		}
		t.unsupported(at, "an assertion or a case of type "+types.TypeString(target, t.qualifier)+" on an any (go2lean has basic types, errors, structs of the package, named types of the package that are not functions and have no Error method, and interfaces)")
	case isError(subject):
		if isAny(target) {
			t.usesAny = true
			return probe{s: fmt.Sprintf("(Option.map GoAny.err %s)", x), ok: true}
		}
		if ref, ok := t.errRefOf(target); ok && ref.tn != nil {
			if !t.checkErrType(ref.tn, at) {
				return probe{}
			}
			return probe{s: fmt.Sprintf("(match %s with | some e => %s %v e | none => none)", x, ref.typedCall("Err.asType"), ref.ptr),
				wrap: ref.ptr, ok: true}
		}
		t.unsupported(at, "an assertion or a case of type "+types.TypeString(target, t.qualifier)+" on an error (go2lean has the error types of the package, and pointers to them)")
	}
	return probe{}
}

// errorMethods are the names of the methods of the dynamic types of the
// errors that the model makes, apart from the error types of the program:
// errors.New, fmt.Errorf, errors.Join, *strconv.NumError and the errors of
// the models of os, io, net/url and net/http (*fs.PathError,
// *os.SyscallError, syscall.Errno, *url.Error, *net.OpError). An interface
// with a method of another name is implemented by none of them. A new
// model of an error type with another method must add its name here.
var errorMethods = map[string]bool{"Error": true, "Unwrap": true, "Is": true, "As": true, "Timeout": true, "Temporary": true}

// errImplements tells if an error in an any (the case err of GoAny) can
// implement the interface iface: "all" if each error does (iface has only
// Error() string), "none" if no error does, and "" if the model cannot tell.
func (t *translator) errImplements(iface *types.Interface) string {
	if types.Implements(types.Universe.Lookup("error").Type(), iface) {
		return "all"
	}
	other := false
	for i := 0; i < iface.NumMethods(); i++ {
		if !errorMethods[iface.Method(i).Name()] {
			other = true
		}
	}
	if !other {
		return ""
	}
	// The error types of the package and of the other packages of the
	// program.
	errI := errorIface()
	seen := map[*types.Package]bool{}
	var walk func(p *types.Package) bool
	walk = func(p *types.Package) bool {
		if seen[p] {
			return false
		}
		seen[p] = true
		scope := p.Scope()
		for _, n := range scope.Names() {
			tn, ok := scope.Lookup(n).(*types.TypeName)
			if !ok {
				continue
			}
			for _, ty := range []types.Type{tn.Type(), types.NewPointer(tn.Type())} {
				if types.Implements(ty, errI) && types.Implements(ty, iface) {
					return true
				}
			}
		}
		for _, q := range p.Imports() {
			if t.isDep(q) && walk(q) {
				return true
			}
		}
		return false
	}
	if walk(t.pkg) {
		return ""
	}
	return "none"
}

// ifaceProbe gives the probe of x.(I) on an any, for an interface I: the
// cases of GoAny whose type implements I. For an interface of the package
// the value is the case of I; for another interface (fmt.Stringer, an
// interface literal) the model has no type, so the probe is opaque: some x.
func (f *funcCtx) ifaceProbe(at ast.Node, x string, target types.Type, iface *types.Interface) probe {
	t := f.t
	name := types.TypeString(target, t.qualifier)
	it := t.ifaceOf(target)
	var arms []string
	for _, c := range t.anyCases(t.anyStructs, t.anyNamed) {
		if !types.Implements(c.Type, iface) {
			continue
		}
		if it == nil {
			arms = append(arms, fmt.Sprintf("| .%s _ => some %s", c.Ctor, x))
			continue
		}
		named, _ := c.Type.(*types.Named)
		if _, isStruct := c.Type.Underlying().(*types.Struct); !isStruct || named == nil {
			t.unsupported(at, "an assertion or a case of type "+name+" on an any: the type "+types.TypeString(c.Type, t.qualifier)+" implements it, and the interface has a case only for each struct type")
			return probe{}
		}
		arms = append(arms, fmt.Sprintf("| .%s v => some (%s.%s v)", c.Ctor, leanName(it.Name()), leanName(named.Obj().Name())))
	}
	switch t.errImplements(iface) {
	case "all":
		if it != nil {
			t.unsupported(at, "an assertion or a case of type "+name+" on an any: each error implements it, and the interface has a case only for each struct type")
			return probe{}
		}
		arms = append(arms, fmt.Sprintf("| .err _ => some %s", x))
	case "":
		t.unsupported(at, "an assertion or a case of type "+name+" on an any: an error in the any can implement it, and the model does not know the dynamic type of an error")
		return probe{}
	}
	arms = append(arms, "| _ => none")
	return probe{s: fmt.Sprintf("(match %s with %s)", x, strings.Join(arms, " ")), ok: true, opaque: it == nil}
}

// opaqueUse reports a use of the value of an assertion to an interface that
// the model has no type for.
func (t *translator) opaqueUse(at ast.Node, target types.Type) {
	t.unsupported(at, "the value of an assertion to "+types.TypeString(target, t.qualifier)+" (the model has a type only for the interfaces of the package; use _, ok := x.(I), or a case of a type switch whose value is not used)")
}

// usesObj tells if n uses obj.
func (t *translator) usesObj(n ast.Node, obj types.Object) bool {
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == obj {
			found = true
		}
		return !found
	})
	return found
}

// dynSubject tells if a type assertion or a type switch is on any or on an
// error, which this file translates.
func (t *translator) dynSubject(ty types.Type) bool {
	return ty != nil && (isAny(ty) || isError(ty))
}

// assertExpr translates x.(T) on an any or an error: it panics if the dynamic
// type is not T.
func (f *funcCtx) assertExpr(e *ast.TypeAssertExpr) string {
	t := f.t
	subject := t.info.Types[e.X].Type
	p := f.probeOf(e, atom(f.value(e.X)), subject, t.info.Types[e.Type].Type)
	if !p.ok {
		return "sorry"
	}
	if p.opaque {
		t.opaqueUse(e, t.info.Types[e.Type].Type)
		return "sorry"
	}
	// The pattern variable is a fresh name: a Go local named v is a mutable
	// variable of Lean, which a pattern inside (← ...) cannot shadow (#775).
	v := f.tmp("asv")
	some := v
	if p.wrap {
		some = "(some " + v + ")"
	}
	return fmt.Sprintf("(← match %s with | some %s => pure %s | none => throw (.panic \"interface conversion\"))", p.s, v, some)
}

// assertOk translates `v, ok := x.(T)` on an any or an error: the value (the
// zero value of T if the dynamic type is not T) and the Bool.
func (f *funcCtx) assertOk(e *ast.TypeAssertExpr, blankValue bool) (string, bool) {
	t := f.t
	subject := t.info.Types[e.X].Type
	target := t.info.Types[e.Type].Type
	p := f.probeOf(e, atom(f.value(e.X)), subject, target)
	if !p.ok {
		return "", false
	}
	if p.opaque {
		if !blankValue {
			t.opaqueUse(e, target)
			return "", false
		}
		// The value is not used: the model keeps x.
		return fmt.Sprintf("match %s with | some v => (v, true) | none => (GoAny.nil, false)", p.s), true
	}
	some := "v"
	if p.wrap {
		some = "(some v)"
	}
	return fmt.Sprintf("match %s with | some v => (%s, true) | none => (%s, false)", p.s, some, t.zero(target, e)), true
}

// dynTypeSwitch translates a type switch on an any or an error: an if-let
// chain, because a case can be a type that GoAny has no case for.
func (f *funcCtx) dynTypeSwitch(s *ast.TypeSwitchStmt, x ast.Expr, subject types.Type, ind int) {
	t := f.t
	xs := f.tmp("x")
	f.line(ind, fmt.Sprintf("let %s := %s", xs, f.value(x)))
	isNilTest := xs + ".isNil"
	if isError(subject) {
		isNilTest = xs + ".isNone"
	}
	var def *ast.CaseClause
	first := true
	f.switches++
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		if cc.List == nil {
			def = cc
			continue
		}
		obj := t.info.Implicits[cc]
		bind := func(valueLine string) {
			if obj != nil {
				f.line(ind+1, fmt.Sprintf("let %s := %s", f.declare(obj, obj.Name(), 0), valueLine))
			}
		}
		head := "if "
		if !first {
			head = "else if "
		}
		first = false
		if len(cc.List) == 1 {
			switch {
			case isNil(t.info, cc.List[0]):
				f.line(ind, head+isNilTest+" then")
				bind(xs)
			default:
				p := f.probeOf(cc, xs, subject, t.info.Types[cc.List[0]].Type)
				if !p.ok {
					continue
				}
				if p.opaque {
					if obj != nil && t.usesObj(cc, obj) {
						t.opaqueUse(cc, t.info.Types[cc.List[0]].Type)
						continue
					}
					f.line(ind, fmt.Sprintf("%s%s.isSome then", head, p.s))
					f.block(cc.Body, ind+1)
					continue
				}
				tmp := f.tmp("v")
				f.line(ind, fmt.Sprintf("%slet some %s := %s then", head, tmp, p.s))
				if p.wrap {
					bind("some " + tmp)
				} else {
					bind(tmp)
				}
			}
		} else {
			// More than one type: the value keeps the type of the switch.
			var tests []string
			for _, ce := range cc.List {
				if isNil(t.info, ce) {
					tests = append(tests, isNilTest)
					continue
				}
				p := f.probeOf(cc, xs, subject, t.info.Types[ce].Type)
				if !p.ok {
					continue
				}
				tests = append(tests, p.s+".isSome")
			}
			if len(tests) == 0 {
				continue
			}
			f.line(ind, head+strings.Join(tests, " || ")+" then")
			bind(xs)
		}
		f.block(cc.Body, ind+1)
	}
	if def != nil {
		if first {
			f.line(ind, "do")
			f.block(def.Body, ind+1)
		} else {
			f.line(ind, "else")
			f.block(def.Body, ind+1)
		}
	} else if !first {
		f.line(ind, "else")
		f.line(ind+1, "pure ()")
	}
	f.switches--
}
