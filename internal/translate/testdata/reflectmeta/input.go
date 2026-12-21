// Package reflectmeta uses the read-only type metadata of reflect (#620).
package reflectmeta

import "reflect"

func Kinds(x int64, p *int, b []byte) (reflect.Kind, reflect.Kind, bool) {
	v := reflect.ValueOf(x)
	t := reflect.TypeOf(p)
	return v.Kind(), t.Kind(), reflect.TypeOf(b) == reflect.TypeOf([]uint8{})
}

// The nil interface: an invalid Value and a nil Type.
func Nil() (bool, reflect.Kind, bool) {
	v := reflect.ValueOf(nil)
	return v.IsValid(), v.Kind(), reflect.TypeOf(nil) == nil
}

func Name(k reflect.Kind) string { return k.String() }

func IsInt(k reflect.Kind) bool { return k == reflect.Int || k == reflect.Pointer }

// Untyped constants take their default type.
func Defaults() (string, string, string, string) {
	return reflect.TypeOf(1).Name(), reflect.TypeOf('a').Name(), reflect.TypeOf(1.5).String(), reflect.TypeOf("s").Kind().String()
}

func Composite(m map[[2]byte]uint16, p *[]*uint32, a [3]rune) (string, string, int, string, string) {
	t := reflect.TypeOf(m)
	return t.String(), t.Key().Name(), reflect.TypeOf(a).Len(), reflect.TypeOf(p).Elem().Elem().String(), t.PkgPath()
}

// The operand is evaluated, and can panic.
func Operand(s []int, i int) reflect.Kind {
	return reflect.ValueOf(s[i]).Kind()
}

func ValueType(x uintptr) reflect.Type {
	return reflect.ValueOf(x).Type()
}

func Zero() (bool, bool) {
	var v reflect.Value
	var t reflect.Type
	return v.IsValid(), t == nil
}

func Switch(s []string) int {
	switch reflect.TypeOf(s).Kind() {
	case reflect.Slice, reflect.Array:
		return 1
	case reflect.Map:
		return 2
	}
	return 0
}

// A Type and a Value that the package makes can be stored and passed.
type entry struct {
	t reflect.Type
	v reflect.Value
}

// An unexported function gets only the Types and Values of the package.
func describe(e entry) string { return e.t.String() + e.v.Kind().String() }

func Describe() string {
	kinds := []entry{{reflect.TypeOf(0), reflect.ValueOf("")}, {}}
	return describe(kinds[0])
}

// A switch on a Type compares the types.
func TypeSwitch(b []byte) int {
	switch reflect.TypeOf(b) {
	case reflect.TypeOf(""), reflect.TypeOf([]uint8{}):
		return 1
	}
	return 2
}
