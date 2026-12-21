// Package reflectmeta compares the read-only reflect metadata (#620) with Go:
// the nil interface, typed nils, every predeclared kind that the model has,
// unnamed composites, the invalid Value, and the panics of the metadata
// methods.
package reflectmeta

import (
	htmltemplate "html/template"
	"io"
	"reflect"
	texttemplate "text/template"
)

func kinds(vs ...reflect.Value) string {
	s := ""
	for _, v := range vs {
		s += v.Kind().String() + ","
	}
	return s
}

//lean:ensures true
func Basic(b bool, i int, i8 int8, i16 int16, i32 int32, i64 int64) string {
	return kinds(reflect.ValueOf(b), reflect.ValueOf(i), reflect.ValueOf(i8), reflect.ValueOf(i16),
		reflect.ValueOf(i32), reflect.ValueOf(i64))
}

//lean:ensures true
func Unsigned(u uint, u8 uint8, u16 uint16, u32 uint32, u64 uint64, p uintptr) string {
	return kinds(reflect.ValueOf(u), reflect.ValueOf(u8), reflect.ValueOf(u16), reflect.ValueOf(u32),
		reflect.ValueOf(u64), reflect.ValueOf(p))
}

//lean:ensures true
func Others(f float64, g float32, s string, r rune, c byte) string {
	return kinds(reflect.ValueOf(f), reflect.ValueOf(g), reflect.ValueOf(s), reflect.ValueOf(r), reflect.ValueOf(c))
}

// The names and strings of the predeclared types, byte and rune included.
//
//lean:ensures true
func Names(n int) (string, string, string, string, string, string, string) {
	var r rune
	var b byte
	return reflect.TypeOf(n).Name(), reflect.TypeOf(r).Name(), reflect.TypeOf(b).String(),
		reflect.TypeOf(uintptr(0)).Name(), reflect.TypeOf(float32(0)).String(), reflect.TypeOf(true).Name(),
		reflect.TypeOf(n).PkgPath()
}

// Untyped constants take their default type.
//
//lean:ensures true
func Defaults() (string, string, string, string, string) {
	return reflect.TypeOf(1).String(), reflect.TypeOf('x').String(), reflect.TypeOf(2.5).String(),
		reflect.TypeOf("").String(), reflect.TypeOf(1 < 2).String()
}

// The nil interface.
//
//lean:ensures true
func Nil() (bool, reflect.Kind, string, bool, bool) {
	v := reflect.ValueOf(nil)
	return v.IsValid(), v.Kind(), v.Kind().String(), reflect.TypeOf(nil) == nil, reflect.TypeOf(nil) != nil
}

// The zero Value and the zero Type.
//
//lean:ensures true
func Zero() (bool, reflect.Kind, bool) {
	var v reflect.Value
	var t reflect.Type
	return v.IsValid(), v.Kind(), t == nil
}

// Typed nils have a type and a valid Value.
//
//lean:ensures true
func TypedNil() (string, string, string, bool, bool, bool) {
	var p *int
	var s []byte
	var m map[string]bool
	vp, vs, vm := reflect.ValueOf(p), reflect.ValueOf(s), reflect.ValueOf(m)
	return reflect.TypeOf(p).String() + " " + vp.Kind().String(), reflect.TypeOf(s).String() + " " + vs.Kind().String(),
		reflect.TypeOf(m).String() + " " + vm.Kind().String(), vp.IsValid(), vs.IsValid(), reflect.TypeOf(p) == nil
}

//lean:ensures true
func Composites(n int) (string, string, string, string, string, string) {
	var a [3]int16
	var z [0]string
	var pa *[2][]uint64
	mk := map[[2]byte]int32{}
	return reflect.TypeOf(a).String(), reflect.TypeOf(z).String(), reflect.TypeOf(pa).String(),
		reflect.TypeOf(mk).String(), reflect.TypeOf(new(int)).String(), reflect.TypeOf(pa).Name()
}

//lean:ensures true
func Structure() (int, int, string, string, string, string) {
	var a [7]uint32
	var pa *[2][]uint64
	mk := map[[4]byte]bool{}
	t := reflect.TypeOf(mk)
	return reflect.TypeOf(a).Len(), t.Key().Len(), t.Key().Elem().Name(), t.Elem().String(),
		reflect.TypeOf(pa).Elem().Elem().Elem().Kind().String(), reflect.TypeOf(pa).Elem().Kind().String()
}

// Type identity.
//
//lean:ensures true
func Equal(x int, y int64) (bool, bool, bool, bool, bool, bool) {
	var b []byte
	var u []uint8
	var r []rune
	var i []int32
	var p *int
	return reflect.TypeOf(x) == reflect.TypeOf(y), reflect.TypeOf(b) == reflect.TypeOf(u),
		reflect.TypeOf(r) == reflect.TypeOf(i), reflect.TypeOf(p) == reflect.TypeOf(new(int)),
		reflect.TypeOf([2]int{}) != reflect.TypeOf([3]int{}), reflect.ValueOf(x).Type() == reflect.TypeOf(x)
}

// Kind.String of every value of a byte, the unknown kinds included.
//
//lean:ensures true
func KindString(k uint8, big uint64) (string, string) {
	return reflect.Kind(k).String(), reflect.Kind(big).String()
}

// Kind constants and a switch on a kind.
//
//lean:ensures true
func Classify(k uint8) int {
	switch reflect.Kind(k) {
	case reflect.Invalid:
		return 0
	case reflect.Slice, reflect.Array:
		return 1
	case reflect.Map:
		return 2
	case reflect.Pointer:
		return 3
	case reflect.Struct, reflect.Interface, reflect.Func, reflect.Chan:
		return 4
	}
	if reflect.Kind(k) == reflect.Ptr || reflect.Kind(k) > reflect.UnsafePointer {
		return 5
	}
	return 6
}

// The invalid Value has no type: Type panics, Kind and IsValid do not.
//
//lean:ensures true
func InvalidType() string {
	return reflect.ValueOf(nil).Type().String()
}

// A method of the nil Type panics.
//
//lean:ensures true
func NilTypeKind() reflect.Kind {
	return reflect.TypeOf(nil).Kind()
}

//lean:ensures true
func NilTypeName() string {
	return reflect.TypeOf(nil).Name()
}

// Elem, Key and Len of a type that has none panic.
//
//lean:ensures true
func ElemPanics(n int) string {
	return reflect.TypeOf(n).Elem().String()
}

//lean:ensures true
func KeyPanics(s []int) string {
	return reflect.TypeOf(s).Key().String()
}

//lean:ensures true
func LenPanics(s []int) int {
	return reflect.TypeOf(s).Len()
}

// Elem of a typed nil pointer type is metadata, and does not panic.
//
//lean:ensures true
func NilPtrElem() string {
	var p *[]string
	return reflect.TypeOf(p).Elem().String()
}

// The operand is evaluated, with its panics.
//
//lean:ensures true
func Operand(s []int, i int) reflect.Kind {
	return reflect.ValueOf(s[i]).Kind()
}

// The operand is evaluated, with its effects.
var count int

func bump(n int) int {
	count += n
	if count > 100 {
		panic("too many")
	}
	return count
}

//lean:ensures true
func Effects(n int) (int, string) {
	count = 0
	t := reflect.TypeOf(bump(n))
	_ = reflect.ValueOf(bump(n))
	return count, t.String()
}

// A Kind is a uint: conversions, arithmetic and order.
//
//lean:ensures true
func KindArith(k uint8) (uint8, int, bool) {
	return uint8(reflect.Kind(k)) + uint8(reflect.Map), int(reflect.Kind(k) * 3), reflect.Kind(k) < reflect.String
}

type pair struct {
	t reflect.Type
	v reflect.Value
	k reflect.Kind
}

func describe(p pair) string {
	if p.t == nil {
		return "nil " + p.v.Kind().String()
	}
	return p.t.String() + " " + p.v.Kind().String()
}

// Types, Values and Kinds in structs, slices and maps of the package.
//
//lean:ensures true
func Stored(n int, s string) (bool, string, string, int) {
	ps := []pair{{reflect.TypeOf(n), reflect.ValueOf(s), reflect.String}, {}}
	m := map[reflect.Kind]int{reflect.Int: 1}
	m[ps[0].v.Kind()] += 2
	return ps[1].t == nil, describe(ps[0]), describe(ps[1]), m[reflect.String] + m[reflect.Int] + int(ps[0].k)
}

// A switch on a Type compares the types.
//
//lean:ensures true
func TypeSwitch(n int) int {
	var b []byte
	t := reflect.TypeOf(b)
	if n%2 == 0 {
		t = reflect.TypeOf(n)
	}
	switch t {
	case reflect.TypeOf(""), reflect.TypeOf([]uint8{}):
		return 1
	case reflect.TypeOf(0):
		return 2
	}
	return 3
}

// Typed nil conversions and constants are not evaluated: they have no
// effect, and the model has no nil slice.
//
//lean:ensures true
func NilConversions() (string, string, string, bool, string) {
	return reflect.TypeOf((*int)(nil)).String(), reflect.TypeOf([]byte(nil)).String(),
		reflect.TypeOf(map[string][]int(nil)).String(), reflect.ValueOf((*[2]bool)(nil)).IsValid(),
		reflect.TypeOf(uint16(7)).Name()
}

var htmlTemplateType = reflect.TypeOf((*htmltemplate.Template)(nil)).Elem()
var textTemplateType = reflect.TypeOf(new(texttemplate.Template)).Elem()
var readerType = reflect.TypeOf(new(io.Reader)).Elem()
var nilType = reflect.TypeOf(nil)

//lean:ensures true
func NominalIdentity() (bool, bool, bool, bool) {
	return htmlTemplateType.String() == textTemplateType.String(),
		htmlTemplateType != textTemplateType,
		textTemplateType == reflect.TypeOf((*texttemplate.Template)(nil)).Elem(),
		nilType == nil
}

//lean:ensures true
func NominalText() (string, string, string, string, string, string) {
	p := reflect.TypeOf((*io.Reader)(nil))
	return readerType.Name(), readerType.PkgPath(), readerType.String(),
		p.Name(), p.PkgPath(), p.String()
}

//lean:ensures true
func NominalKinds() (reflect.Kind, reflect.Kind, reflect.Kind, bool) {
	v := reflect.ValueOf((*io.Reader)(nil))
	return htmlTemplateType.Kind(), readerType.Kind(), v.Kind(), v.IsValid() && v.Type().Elem() == readerType
}

//lean:may_panic
//lean:ensures true
func NominalWrongElem() reflect.Kind {
	return readerType.Elem().Kind()
}

type Nominal struct{}

var nominalType = reflect.TypeOf((*Nominal)(nil)).Elem()

//lean:ensures true
func LocalPkgPath() (string, string) {
	return nominalType.PkgPath(), reflect.TypeOf(new(Nominal)).Elem().PkgPath()
}

func namedBump(n int) *Nominal {
	bump(n)
	return nil
}

//lean:may_panic
//lean:ensures true
func NominalEffects(n int) (int, string) {
	count = 0
	t := reflect.TypeOf(namedBump(n)).Elem()
	return count, t.Name()
}
