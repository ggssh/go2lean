// Package reflectreject uses reflect beyond the read-only type metadata
// that go2lean has (#620): each use is rejected.
package reflectreject

import (
	"fmt"
	"reflect"
	"time"
)

// The dynamic type of an interface is not known.
func Dynamic(x any, err error) (reflect.Kind, reflect.Type) {
	return reflect.ValueOf(x).Kind(), reflect.TypeOf(err)
}

type Celsius int

type Point struct{ X, Y int }

// Defined types have names, methods and fields that the model lacks.
func Named(c Celsius, d time.Duration, p *Celsius, s []Celsius) (string, string, string, string) {
	return reflect.TypeOf(c).Name(), reflect.TypeOf(d).String(), reflect.TypeOf(p).String(), reflect.TypeOf(s).String()
}

// Kinds that the model has no constructor of.
func Kinds(ch chan int, f func(), p Point, z complex128) (reflect.Kind, reflect.Kind, reflect.Kind, reflect.Kind) {
	return reflect.TypeOf(ch).Kind(), reflect.TypeOf(f).Kind(), reflect.TypeOf(p).Kind(), reflect.TypeOf(z).Kind()
}

func Generic[T any](x T) reflect.Kind {
	return reflect.TypeOf(x).Kind()
}

// Equality of Values compares what they hold.
func ValueEqual(x, y int) bool {
	return reflect.ValueOf(x) == reflect.ValueOf(y)
}

// The payload of a Value.
func Payload(x int, p *int) (int64, reflect.Value, any, bool, string) {
	v := reflect.ValueOf(x)
	return v.Int(), reflect.ValueOf(p).Elem(), v.Interface(), reflect.ValueOf(p).IsNil(), v.String()
}

// Mutation and addressability.
func Mutate(p *int) bool {
	v := reflect.ValueOf(p)
	v.Elem().SetInt(3)
	return v.CanSet()
}

// Fields, methods, tags and sizes of a Type.
func Structure(t reflect.Type) (int, string, uintptr, bool, int) {
	return t.NumField(), t.Field(0).Tag.Get("json"), t.Size(), t.Comparable(), t.NumMethod()
}

// Functions of reflect other than ValueOf and TypeOf.
func Others(x, y []int) (bool, reflect.Value, reflect.Value, reflect.Type) {
	return reflect.DeepEqual(x, y), reflect.Zero(reflect.TypeOf(x)), reflect.New(reflect.TypeOf(x)), reflect.PointerTo(reflect.TypeOf(x))
}

// A Type compared with an interface that can hold another dynamic type.
func MixedCompare(t reflect.Type, x any) bool {
	return t == x
}

// A Value or a Type in an any.
func Escape(n int) (any, any) {
	return reflect.ValueOf(n), reflect.TypeOf(n)
}

func Print(n int) string {
	return fmt.Sprint(reflect.ValueOf(n))
}

func MethodValue(t reflect.Type) func() reflect.Kind {
	return t.Kind
}

func ValueKey(m map[reflect.Value]int, n int) int {
	return m[reflect.ValueOf(n)]
}

// An exported variable that another package can set.
var Default reflect.Type

// The same in a composite with no call.
var Types = []reflect.Type{}

type T struct{}

// A method can be called from another package through an interface.
func (T) kind(t reflect.Type) reflect.Kind { return t.Kind() }

// The caller can call the result with any Type.
func Checker() func(reflect.Type) bool {
	return func(t reflect.Type) bool { return t == nil }
}

type holder struct{ f func() reflect.Value }

// A parameter that holds a Value from the caller.
func Callback(h *holder) bool { return h.f().IsValid() }

type pair struct {
	t reflect.Type
	v reflect.Value
}

// A struct with a Value in it compares the values.
func PairEqual(n int) bool {
	a := pair{reflect.TypeOf(n), reflect.ValueOf(n)}
	b := pair{reflect.TypeOf(n), reflect.ValueOf(n + 1)}
	return a == b
}

// A switch compares the Values too.
func ValueSwitch(n int) int {
	switch reflect.ValueOf(n) {
	case reflect.ValueOf(1):
		return 1
	}
	return 0
}
