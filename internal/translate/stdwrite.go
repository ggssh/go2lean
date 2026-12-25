package translate

import (
	"go/types"
	"reflect"
	"strings"
)

// The ways to write an error inside one of the standard library that name no
// field of it (stdErrorWrites, issue #930). Each rule lists what is harmless, and
// all else counts as a write, so a new method of a Go release counts too.

// unwrapsMany tells if fn is a method Unwrap of an interface that does not give
// one error. Unwrap() []error of an error of errors.Join, or of fmt.Errorf with
// more than one %w, gives the slice that the error has. The type of that error is
// not exported, so the call needs an interface; the result can be a type
// parameter.
func unwrapsMany(fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	if fn.Name() != "Unwrap" || sig.Recv() == nil || !types.IsInterface(sig.Recv().Type()) {
		return false
	}
	return sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Universe.Lookup("error").Type())
}

// reflectReads is the functions of package reflect, and the methods of its
// types, that write nothing and give no pointer, slice or function that the code
// could not get without reflect. Value.Interface is one: it gives a value that a
// field or an element has, and a pointer to a field needs Addr. Not here: Set*,
// Convert (a pointer to a type of the program with the same fields), Method* and
// Call* (they can call Unwrap() []error), Addr, Slice, Pointer, NewAt, Seq, ...
var reflectReads = map[string]bool{}

func init() {
	for _, n := range strings.Fields(`
		TypeOf TypeFor ValueOf DeepEqual Indirect New Zero MakeSlice MakeMap MakeMapWithSize
		PointerTo PtrTo SliceOf MapOf ArrayOf
		Bool Bytes CanAddr CanComplex CanConvert CanFloat CanInt CanInterface CanSet CanUint Cap Close
		Comparable Complex Elem Equal Field FieldByIndex FieldByIndexErr FieldByName Float Index Int Interface
		IsNil IsValid IsZero Kind Len MapIndex MapKeys MapRange NumField NumMethod OverflowComplex OverflowFloat
		OverflowInt OverflowUint String Type Uint
		Key Value Next
		Align AssignableTo Bits ConvertibleTo Implements In IsVariadic Name NumIn NumOut Out PkgPath Size
		Get Lookup IsExported Error`) {
		reflectReads[n] = true
	}
}

// reflectWrite tells if fn is a function or a method of package reflect that is
// not one of reflectReads.
func reflectWrite(fn *types.Func) bool {
	return fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && !reflectReads[fn.Name()]
}

// valueMethods gives the methods of reflect.Value, by name.
var valueMethods = func() map[string]reflect.Type {
	out := map[string]reflect.Type{"Methods": nil} // of Go 1.26
	ty := reflect.TypeFor[reflect.Value]()
	for i := 0; i < ty.NumMethod(); i++ {
		out[ty.Method(i).Name] = ty.Method(i).Type
	}
	return out
}()

// reflectIface tells if fn is a method of an interface that a reflect.Value can
// have and that is not one of reflectReads: interface{ Set(reflect.Value) }, or
// interface{ Set(T) } with a type parameter T. The package of the interface need
// not import reflect.
func reflectIface(fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	if sig.Recv() == nil || !types.IsInterface(sig.Recv().Type()) || reflectReads[fn.Name()] {
		return false
	}
	var tys []types.Type
	for _, tup := range []*types.Tuple{sig.Params(), sig.Results()} {
		for i := 0; i < tup.Len(); i++ {
			tys = append(tys, tup.At(i).Type())
		}
	}
	m, isValue := valueMethods[fn.Name()]
	var want []string
	if m != nil {
		for i := 1; i < m.NumIn(); i++ { // 0 is the receiver
			want = append(want, m.In(i).String())
		}
		for i := 0; i < m.NumOut(); i++ {
			want = append(want, m.Out(i).String())
		}
		isValue = sig.Params().Len() == m.NumIn()-1 && len(tys) == len(want)
	}
	for i, ty := range tys {
		reflects := false
		typesIn(ty, func(ty types.Type) {
			n, ok := ty.(*types.Named)
			reflects = reflects || ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect"
		})
		if reflects {
			return true
		}
		if m != nil && isValue && !hasTypeParam(ty, map[types.Type]bool{}) {
			got := types.TypeString(ty, (*types.Package).Name)
			isValue = strings.ReplaceAll(got, "byte", "uint8") == want[i]
		}
	}
	return isValue
}

// convertWrite tells if a conversion from the type from to the type to gives a
// pointer that can write an error of the standard library: each one from an
// unsafe.Pointer to a pointer (one to a string can copy the two words of an
// interface), and one from a pointer to such an error (open) to another type.
// If to is a type parameter, it stands for each type of its constraint. If from
// is one, its values are not known.
func convertWrite(from, to types.Type, open func(types.Type) bool) bool {
	if b, ok := from.Underlying().(*types.Basic); ok && b.Kind() == types.UntypedNil {
		return false
	}
	fp, ok := from.Underlying().(*types.Pointer)
	for _, g := range termsOf(to) {
		if gp, isPtr := g.Underlying().(*types.Pointer); isPtr && (!ok || open(fp.Elem()) && !types.Identical(fp.Elem(), gp.Elem())) {
			return true
		}
	}
	return false
}

// termsOf gives the types of the constraint of a type parameter, or ty alone.
func termsOf(ty types.Type) (out []types.Type) {
	if !isTypeParam(ty) {
		return []types.Type{ty}
	}
	seen := map[types.Type]bool{}
	var walk func(ty types.Type)
	walk = func(ty types.Type) {
		if seen[ty] {
			return
		}
		seen[ty] = true
		switch u := types.Unalias(ty).(type) {
		case *types.Union:
			for i := 0; i < u.Len(); i++ {
				walk(u.Term(i).Type())
			}
			return
		}
		u, ok := ty.Underlying().(*types.Interface)
		if !ok {
			out = append(out, ty)
			return
		}
		for i := 0; i < u.NumEmbeddeds(); i++ {
			walk(u.EmbeddedType(i))
		}
	}
	walk(ty)
	return out
}
