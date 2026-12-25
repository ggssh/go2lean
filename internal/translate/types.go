package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// leanType gives the Lean type of a Go type. Go int and uint are 64 bits wide.
func (t *translator) leanType(ty types.Type, at ast.Node) string {
	ty = types.Unalias(t.substType(ty))
	if isAny(ty) {
		if t.noAny {
			return t.unsupported(at, "the type any in a struct or in a named type (GoAny has a case for each struct)")
		}
		t.usesAny = true
		return "GoAny"
	}
	switch ty.(type) {
	case *types.Slice, *types.Array, *types.Map, *types.Signature:
		if t.containsItself(ty) {
			return t.unsupported(at, "a type that contains itself through a slice, an array, a map or a function (type T struct{ kids []T }): Lean cannot define it (use a field *T, as first child and next sibling, or keep the nodes in a slice or a map outside the node, with //lean:heap on T)")
		}
	}
	switch ty := ty.(type) {
	case *types.Basic:
		switch ty.Kind() {
		case types.Bool, types.UntypedBool:
			return "Bool"
		case types.Int, types.Int64:
			return "Int64"
		case types.Int8:
			return "Int8"
		case types.Int16:
			return "Int16"
		case types.Int32: // also rune
			return "Int32"
		case types.Uint, types.Uint64, types.Uintptr:
			// uintptr is 64 bits, as on the platforms of the releases.
			return "UInt64"
		case types.Uint8: // also byte
			return "UInt8"
		case types.Uint16:
			return "UInt16"
		case types.Uint32:
			return "UInt32"
		case types.String:
			return "GoString"
		case types.Float64, types.UntypedFloat:
			return "Float"
		case types.Float32:
			return "Float32"
		}
		return t.unsupported(at, "type "+ty.String())
	case *types.TypeParam:
		return leanName(ty.Obj().Name())
	case *types.Named:
		if l, ok := sysType(ty); ok {
			if isSyncMap(ty) {
				if t.noAny {
					// The values of a sync.Map are an any (GoAny), and GoAny has a case for
					// each struct: the Lean types would be mutually recursive.
					return t.unsupported(at, "a sync.Map in a struct or in a named type (its values are an any, and the sum type of any has a case for each struct: use a sync.Map variable)")
				}
				t.usesAny = true
			}
			return l
		}
		if _, ok := ty.Underlying().(*types.Struct); ok && ty.Obj().Pkg() == t.pkg {
			if heapNamed(ty) != nil && t.heapValue == 0 {
				// A value of a marked type would be a copy of a node: the
				// model has the node only in the heap (issue #90).
				return t.heapNeeds(at, "a value of the //lean:heap type "+ty.Obj().Name()+" (use a pointer *"+ty.Obj().Name()+")")
			}
			if ty.TypeArgs().Len() == 0 {
				return t.typeRef(ty.Obj().Name())
			}
			if ty.TypeArgs().Len() > 0 {
				args := []string{t.typeRef(ty.Obj().Name())}
				for i := 0; i < ty.TypeArgs().Len(); i++ {
					t.checkTypeArg(ty.TypeArgs().At(i), at)
					args = append(args, atom(t.leanType(ty.TypeArgs().At(i), at)))
				}
				return "(" + strings.Join(args, " ") + ")"
			}
			return leanName(ty.Obj().Name())
		}
		if it := t.ifaceOf(ty); it != nil {
			if t.noAny {
				return t.unsupported(at, "the interface "+it.Name()+" in a struct or in a named type (the sum type of an interface has a case for each struct)")
			}
			return t.typeRef(it.Name())
		}
		if plainNamed(ty) {
			if ty.Obj().Pkg() == t.pkg {
				return t.typeRef(ty.Obj().Name())
			}
			if t.isDep(ty.Obj().Pkg()) {
				if t.depLeftOut(at, ty.Obj()) {
					return "sorry"
				}
				t.useDep(ty.Obj().Pkg())
				return t.depModule(ty.Obj().Pkg()) + "." + leanName(ty.Obj().Name())
			}
		}
		if _, ok := ty.Underlying().(*types.Struct); ok && t.isDep(ty.Obj().Pkg()) {
			if t.depLeftOut(at, ty.Obj()) {
				return "sorry"
			}
			t.useDep(ty.Obj().Pkg())
			name := t.depModule(ty.Obj().Pkg()) + "." + leanName(ty.Obj().Name())
			if ty.TypeArgs().Len() == 0 {
				return name
			}
			// An instance of a generic struct of another package (issue
			// #146), as one of the package.
			args := []string{name}
			for i := 0; i < ty.TypeArgs().Len(); i++ {
				t.checkTypeArg(ty.TypeArgs().At(i), at)
				args = append(args, atom(t.leanType(ty.TypeArgs().At(i), at)))
			}
			return "(" + strings.Join(args, " ") + ")"
		}
		if isError(ty) {
			return "(Option Go2Lean.Err)"
		}
		if ty.Obj().Pkg() != nil {
			if l, ok := stdErrTypes[ty.Obj().Pkg().Path()+"."+ty.Obj().Name()]; ok {
				return l
			}
		}
		return t.unsupportedNamed(at, ty)
	case *types.Tuple:
		if ty.Len() == 0 {
			return "Unit"
		}
		parts := make([]string, ty.Len())
		for i := range parts {
			parts[i] = t.leanType(ty.At(i).Type(), at)
		}
		if len(parts) == 1 {
			return parts[0]
		}
		return "(" + strings.Join(parts, " × ") + ")"
	case *types.Slice:
		return "(Slice " + t.leanType(ty.Elem(), at) + ")"
	case *types.Array:
		// An array is a value in Go, and so is a Slice in the model.
		return "(Slice " + t.leanType(ty.Elem(), at) + ")"
	case *types.Map:
		if isFloat(ty.Key()) {
			return t.unsupported(at, "a map with float keys (NaN is not equal to itself, so the model of a map cannot look a key up)")
		}
		if keyHasInterface(ty.Key(), map[types.Type]bool{}) {
			return t.unsupported(at, "a map with an interface key (any, error or another interface), or a key that holds one (issue #340): Go compares the dynamic types and values, and panics for a key that cannot be hashed, and the model of a map needs an equality of the keys that the sum types of go2lean do not have")
		}
		switch ty.Elem().Underlying().(type) {
		case *types.Pointer:
			if isHeapPtr(ty.Elem()) {
				break // an address of the heap is a value (issue #90)
			}
			// m[k] would be a second name for the same memory.
			return t.unsupportedShared(at, "a map of pointers (shared memory)", RuleUnclassified)
		}
		return "(GoMap " + atom(t.leanType(ty.Key(), at)) + " " + atom(t.leanType(ty.Elem(), at)) + ")"
	case *types.Pointer:
		if l, ok := sysType(ty); ok {
			return l // *os.File
		}
		if n := heapPtrElem(ty); n != nil {
			// An address in the store of a marked type (issue #90).
			if n.Obj().Pkg() != t.pkg {
				return t.heapNeeds(at, "a pointer to the //lean:heap type "+n.Obj().Name()+" of another package")
			}
			return "(Option (Ref " + t.typeRef(n.Obj().Name()) + "))"
		}
		// A pointer with one owner (see lean/Go2Lean/Ptr.lean).
		t.noFuncIn(ty.Elem(), at, "a pointer")
		return "(Option " + t.leanType(ty.Elem(), at) + ")"
	case *types.Signature:
		return t.funcType(ty, at)
	case *types.Interface:
		return t.unsupported(at, "interfaces")
	case *types.Struct:
		if isEmptyStruct(ty) {
			return "Unit" // struct{}, which has one value (issue #928)
		}
	case *types.Chan:
		return t.unsupported(at, "channels")
	}
	return t.unsupported(at, "type "+types.TypeString(ty, t.qualifier))
}

// unitValue is struct{}{} in the model. It is not (), of which strip would
// take the parentheses.
const unitValue = "Unit.unit"

// isEmptyStruct tells if ty is the type struct{} with no name.
func isEmptyStruct(ty types.Type) bool {
	st, ok := types.Unalias(ty).(*types.Struct)
	return ok && st.NumFields() == 0
}

// typeRef gives the Lean name of a type of the package (see qualified). In
// a structure, a field has the name of a type that a later field can use
// (`ID ID; Parent ID`), and Lean reads the name as the field; in a method of
// the structure too.
func (t *translator) typeRef(name string) string {
	return t.qualified(name)
}

// defaultIsZero tells if `default` of the Lean type of a Go type is the Go
// zero value of the type. A place that Lean fills with `default` (make, a
// missing key of a map, the Inhabited instance of a structure) is right for
// these types. For the others it is not: a fixed array [2]byte is a Slice,
// whose `default` has no element, and its zero value has two. Code that fills
// such a place uses t.zero (issue #388). A type parameter is true: its
// Inhabited instance comes with the type argument, and checkTypeArg refuses
// an argument that is not true.
func (t *translator) defaultIsZero(ty types.Type) bool {
	ty = t.substType(ty)
	if _, ok := ty.(*types.TypeParam); ok {
		return true
	}
	if t.ifaceOf(ty) != nil || isAny(ty) || isError(ty) {
		return true
	}
	if holdsBytesReader(ty) {
		return false // its zero value has isBytes := true, which default does not
	}
	if _, ok := syncZero(ty); ok {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic, *types.Map, *types.Slice, *types.Pointer, *types.Signature:
		return true
	case *types.Struct:
		// The Inhabited instance of a structure is its zero value {}
		// (structDecl), whatever its fields.
		return true
	case *types.Array:
		return u.Len() == 0
	}
	return false
}

// checkTypeArg refuses a type argument of a generic function or type that
// the model cannot give the zero value of: the Inhabited instance that Lean
// finds for it is `default` (see defaultIsZero), and the body of the generic
// code uses it for `var z T`, make([]T, n) and a missing key of a map.
func (t *translator) checkTypeArg(ty types.Type, at ast.Node) {
	if holdsReflect(ty, map[types.Type]bool{}) {
		// == in the generic code would compare reflect.Values, and the model
		// of a Value has only its type (#620).
		t.unsupported(at, "the type argument "+types.TypeString(ty, t.qualifier)+" (it has a reflect.Type or a reflect.Value in it: the generic code can compare it with ==, and the model of a reflect.Value has only its type)")
		return
	}
	if !t.defaultIsZero(ty) {
		t.unsupported(at, "the type argument "+types.TypeString(ty, t.qualifier)+" (its zero value is not the default of its Lean type, which is what the generic code uses for var z T and make([]T, n); a fixed array has elements in its zero value)")
	}
}

// isBytesReader tells if ty is a bytes.Reader value.
func isBytesReader(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "bytes" && name == "Reader" && !ptr
}

// holdsBytesReader tells if ty is a bytes.Reader value, or a struct or an array with one in it.
func holdsBytesReader(ty types.Type) bool {
	if isBytesReader(ty) {
		return true
	}
	switch u := types.Unalias(ty).Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsBytesReader(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return holdsBytesReader(u.Elem())
	}
	return false
}

// zero gives the Go zero value of a type, as a Lean term.
func (t *translator) zero(ty types.Type, at ast.Node) string {
	ty = t.substType(ty)
	if _, ok := ty.(*types.TypeParam); ok {
		return "default"
	}
	if it := t.ifaceOf(ty); it != nil {
		return leanName(it.Name()) + ".nil"
	}
	if isAny(ty) {
		t.usesAny = true
		return "GoAny.nil"
	}
	if isError(ty) || reflectNamed(ty) == "Type" {
		return "none"
	}
	if _, isStruct := ty.Underlying().(*types.Struct); isStruct && !isBytesReader(ty) && holdsBytesReader(ty) {
		return t.unsupported(at, "the zero value of "+types.TypeString(ty, t.qualifier)+" (it has a bytes.Reader value inside, whose zero value words its errors as bytes.Reader and the model of a struct does not keep that: use a *bytes.Reader from bytes.NewReader)")
	}
	if path, name, ptr := sysNamed(ty); path == "bufio" && name == "Scanner" && !ptr {
		return t.unsupported(at, "the zero value of bufio.Scanner (it has no reader, and Scan panics: use bufio.NewScanner)")
	}
	if z, ok := syncZero(ty); ok {
		if isSyncMap(ty) {
			t.usesAny = true
		}
		return z
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsBoolean != 0 {
			return "false"
		}
		if u.Info()&types.IsInteger != 0 {
			return "0"
		}
		if u.Info()&types.IsString != 0 {
			return "default"
		}
		if u.Info()&types.IsFloat != 0 {
			if u.Kind() == types.Float32 {
				return "(0.0 : Float32)"
			}
			return "(0.0 : Float)"
		}
	case *types.Map:
		return "default"
	case *types.Struct:
		if isEmptyStruct(ty) {
			return unitValue
		}
		return "{}"
	case *types.Slice:
		return "default"
	case *types.Pointer:
		if isSysPtr(ty) {
			return t.unsupported(at, "the zero value of "+types.TypeString(ty, t.qualifier)+" (nil)")
		}
		return "none"
	case *types.Signature:
		// A nil function: none. A call of it panics (GoFunc.get).
		return "none"
	case *types.Array:
		return fmt.Sprintf("Slice.ofList (List.replicate %d %s)", u.Len(), atom(t.zero(u.Elem(), at)))
	}
	return t.unsupported(at, "zero value of "+types.TypeString(ty, t.qualifier))
}

func (t *translator) qualifier(p *types.Package) string {
	if p == t.pkg {
		return ""
	}
	return p.Name()
}

func isSigned(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0 && b.Info()&types.IsUnsigned == 0
}

func isInteger(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

// isFloat tells if a type is float32 or float64 (or a named type of them).
func isFloat(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsFloat != 0
}

func isBool(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// intBits gives the width of a Go integer type.
func intBits(ty types.Type) int {
	b, _ := ty.Underlying().(*types.Basic)
	if b == nil {
		return 0
	}
	switch b.Kind() {
	case types.Int8, types.Uint8:
		return 8
	case types.Int16, types.Uint16:
		return 16
	case types.Int32, types.Uint32:
		return 32
	case types.Int, types.Int64, types.Uint, types.Uint64, types.Uintptr:
		return 64
	}
	return 0
}

// leanKeywords are words that a Lean identifier cannot be without «». The
// tokens of the Lean parser (LeanTokenWords) are added to them in init: the
// words here are the older, hand-written list, which stays so that nothing
// that was escaped is no longer.
var leanKeywords = map[string]bool{
	"at": true, "by": true, "do": true, "else": true, "end": true, "fun": true,
	"have": true, "if": true, "in": true, "let": true, "match": true, "mut": true,
	"namespace": true, "open": true, "return": true, "show": true, "then": true,
	"theorem": true, "def": true, "where": true, "with": true, "from": true,
	"structure": true, "class": true, "instance": true, "import": true,
	"for": true, "unless": true, "try": true, "catch": true, "finally": true,
	"break": true, "continue": true, "true": true, "false": true, "variable": true,
	"universe": true, "section": true, "abbrev": true, "example": true,
	"inductive": true, "deriving": true, "calc": true, "suffices": true,
	"obtain": true, "λ": true, "Type": true, "Prop": true, "Sort": true,
	"local": true, "private": true, "protected": true, "partial": true,
	"noncomputable": true, "macro": true, "syntax": true, "notation": true,
	"invariant": true, "decreasing": true, "while": true, "repeat": true,
	"prefix": true, "infix": true, "infixl": true, "infixr": true, "postfix": true,
	// rec is not a token, but `let rec x` is a recursive definition, so a
	// variable `rec` needs «» (issue #631).
	"rec":    true,
	"result": false,
}

func init() {
	for _, w := range LeanTokenWords {
		leanKeywords[w] = true
	}
}

// leanName makes a Go identifier into a Lean identifier: the name itself, or
// the name in «» if it is not a plain Lean identifier (issue #364):
//   - a token of the Lean parser (matches, using, at, exists, ...), which
//     Lean reads as a keyword; or
//   - a name with a character that Lean does not read as a part of an
//     identifier. Go has letters that Lean has not: é, 世, and λ, which Lean
//     reads as the token of fun.
//
// «x» is the identifier x, and a plain name is never written in «», so the
// mapping is one to one: two Go names never get one Lean name. A Go name has
// no «, » or ', which the other names of the translator use (x', x_1, a
// name in «» that declare makes with a suffix).
func leanName(s string) string {
	if leanKeywords[s] || !plainLeanIdent(s) {
		return "«" + s + "»"
	}
	if leanReserved[s] {
		return s + "'" // see LeanReservedNames (issues #390, #549)
	}
	return s
}

// structDeclNames are the names that Lean declares in the namespace of every
// structure (T.rec, T.recOn, T.casesOn, T.noConfusion, ...): a field of one of
// them is a clash, so leanField writes it with a prime.
var structDeclNames = map[string]bool{
	"rec": true, "recOn": true, "casesOn": true, "noConfusion": true,
	"noConfusionType": true, "below": true, "brecOn": true, "ibelow": true,
	"binductionOn": true,
}

// leanField is the Lean name of a field of a struct. It is leanName, with the
// prime of LeanReservedNames only for the names that a structure can read in
// its own fields and defaults: the types (a field `Int64` hides the type of
// the field after it: `zb : Int64 := 0` is "type expected") and `none`, `some`
// and the values of a default. The other names of the list (`get`, `max`,
// `Err`, ...) are fields as they are: a field is a name of the namespace of its
// struct (`T.get`), a field `Err` or `max` is common, and the library names
// that its methods use are not read as the field, or are a type error if they
// are. `Err` is written `Go2Lean.Err` in a structure.
func leanField(s string) string {
	if structDeclNames[s] {
		// A field `rec` is the recursor T.rec that Lean declares for the
		// structure (issue #631): "constant has already been declared".
		return s + "'"
	}
	if leanKeywords[s] || !plainLeanIdent(s) {
		return "«" + s + "»"
	}
	if leanReserved[s] && s != "Err" && (s[0] >= 'A' && s[0] <= 'Z' || s == "none" || s == "some" || s == "true" || s == "false") {
		return s + "'"
	}
	return s
}

// modelField gives the Lean field name, including the names in Go2Lean.Net.
func modelField(ty types.Type, name string) string {
	if !isNetInterface(ty) {
		return leanField(name)
	}
	if name == "MTU" {
		return "mtu"
	}
	return strings.ToLower(name[:1]) + name[1:]
}

// LeanName is leanName, for the code that writes Lean about a Go package
// (run-diff, refute): the Lean name of a Go name of the package.
func LeanName(s string) string { return leanName(s) }

// plainLeanIdent tells if s is an identifier that Lean reads as one token
// with no «» (Lean.isIdFirst and Lean.isIdRest, with the ' of the names that
// the translator makes from a Go name, x', and without ! and ?).
func plainLeanIdent(s string) bool {
	for i, r := range s {
		switch {
		case r == '_' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || leanLetterLike(r):
		case i > 0 && (r >= '0' && r <= '9' || r == '\'' || leanSubscript(r)):
		default:
			return false
		}
	}
	return s != ""
}

// leanLetterLike is Lean.isLetterLike: the Greek letters except λ, Π and Σ,
// the Coptic letters, the letter-like symbols and the math script letters.
func leanLetterLike(r rune) bool {
	return 0x3b1 <= r && r <= 0x3c9 && r != 0x3bb ||
		0x391 <= r && r <= 0x3a9 && r != 0x3a0 && r != 0x3a3 ||
		0x3ca <= r && r <= 0x3fb ||
		0x1f00 <= r && r <= 0x1ffe ||
		0x2100 <= r && r <= 0x214f ||
		0x1d49c <= r && r <= 0x1d59f
}

// leanSubscript is Lean.isSubScriptAlnum.
func leanSubscript(r rune) bool {
	return 0x2080 <= r && r <= 0x2089 || 0x2090 <= r && r <= 0x209c || 0x1d62 <= r && r <= 0x1d6a
}

// isError tells if a type is the predeclared error interface.
func isError(ty types.Type) bool {
	return types.Identical(ty, types.Universe.Lookup("error").Type())
}

// isString tells if a type is a string type.
func isString(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// isMap tells if a type is a map type.
func isMap(ty types.Type) bool {
	if ty == nil {
		return false
	}
	_, ok := ty.Underlying().(*types.Map)
	return ok
}

// funcType gives the Lean type of a Go function type: an Option of a Lean
// function that can panic, where none is nil. A function with no parameters
// takes a Unit.
func (t *translator) funcType(sig *types.Signature, at ast.Node) string {
	var parts []string
	for i := 0; i < sig.Params().Len(); i++ {
		parts = append(parts, t.leanType(sig.Params().At(i).Type(), at))
	}
	if len(parts) == 0 {
		parts = []string{"Unit"}
	}
	return "(Option (" + strings.Join(parts, " → ") + " → GoM " + atom(t.leanType(sig.Results(), at)) + "))"
}

// noFuncIn rejects a function value behind a pointer: the model has
// function values as parameters, results, variables, fields of structs
// (issue #91) and elements of slices, arrays and maps (issue #45), but a
// pointer has one owner and a function value cannot write through it.
func (t *translator) noFuncIn(elem types.Type, at ast.Node, what string) {
	if _, ok := elem.Underlying().(*types.Signature); ok {
		t.unsupported(at, "a function value in "+what+" (function values are permitted as parameters, results, variables, fields of structs, and elements of slices, arrays and maps)")
	}
}

// keyHasInterface tells if a map key type is an interface, or an array or a
// struct that holds one.
func keyHasInterface(ty types.Type, seen map[types.Type]bool) bool {
	if seen[ty] {
		return false
	}
	seen[ty] = true
	if _, ok := ty.(*types.TypeParam); ok {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Interface:
		return true
	case *types.Array:
		return keyHasInterface(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if keyHasInterface(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsItself tells whether a value of the type ty, a slice, an array, a
// map or a function, can hold another value of the type: type T struct{ kids
// []T }. Lean cannot define such a type.
func (t *translator) containsItself(ty types.Type) bool {
	if self, ok := t.selfTypes[ty]; ok {
		return self
	}
	seen := map[types.Type]bool{}
	var reaches func(p types.Type) bool
	inside := func(p types.Type) bool {
		switch u := p.Underlying().(type) {
		case *types.Slice:
			return reaches(u.Elem())
		case *types.Array:
			return reaches(u.Elem())
		case *types.Pointer:
			return reaches(u.Elem())
		case *types.Map:
			return reaches(u.Key()) || reaches(u.Elem())
		case *types.Signature:
			return reaches(u.Params()) || reaches(u.Results())
		case *types.Struct:
			for i := range u.NumFields() {
				if reaches(u.Field(i).Type()) {
					return true
				}
			}
		}
		return false
	}
	reaches = func(p types.Type) bool {
		if tup, ok := p.(*types.Tuple); ok {
			for i := range tup.Len() {
				if reaches(tup.At(i).Type()) {
					return true
				}
			}
			return false
		}
		if seen[p] || isHeapPtr(p) {
			return false // an address of the heap does not hold its node
		}
		seen[p] = true
		return types.Identical(p.Underlying(), ty) || inside(p)
	}
	self := inside(ty)
	if t.selfTypes == nil {
		t.selfTypes = map[types.Type]bool{}
	}
	t.selfTypes[ty] = self
	return self
}
