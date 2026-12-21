// Package reflectiface passes a reflect.Value or reflect.Type through a
// type parameter or an interface (#620): each is rejected.
package reflectiface

import "reflect"

func eq[T comparable](a, b T) bool { return a == b }

// Generic equality on Values compares what they hold.
func GenericValues(n int) bool {
	return eq(reflect.ValueOf(n), reflect.ValueOf(n+1))
}

type pair struct {
	v reflect.Value
}

func GenericPair(n int) bool {
	return eq(pair{reflect.ValueOf(n)}, pair{reflect.ValueOf(n)})
}

func GenericType(n int) bool {
	return eq(reflect.TypeOf(n), reflect.TypeOf(n))
}

func first[T any](xs []T) T { return xs[0] }

func GenericSlice(n int) reflect.Kind {
	return first([]reflect.Value{reflect.ValueOf(n)}).Kind()
}

type st interface{ String() string }

type kinder interface{ Kind() reflect.Kind }

// A Value or a Type in an interface of the package.
func Iface(n int) (string, reflect.Kind) {
	var x st = reflect.ValueOf(n)
	var k kinder = reflect.TypeOf(n)
	return x.String(), k.Kind()
}

func conv(n int) st { return st(reflect.TypeOf(n)) }

func Conv(n int) string { return conv(n).String() }
