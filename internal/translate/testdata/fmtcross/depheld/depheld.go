// Package depheld has types that only it sees, and that hold an interface where
// fmt does not reach it. Each function also gives the memory that holds the
// interface.
package depheld

import "fmt"

type K interface{ Bar() int }

type ISlice interface{ Slice() int }

type tSlice struct{ v []K }

func (tSlice) Slice() int       { return 1 }
func (x tSlice) String() string { return fmt.Sprint(x.v) }

//lean:trusted
//go:noinline
func MkSlice() (ISlice, []K) {
	s := make([]K, 1)
	return tSlice{s}, s
}

type IArray interface{ Array() int }

type tArray struct{ v [2][]K }

func (tArray) Array() int       { return 1 }
func (x tArray) String() string { return fmt.Sprint(x.v) }

//lean:trusted
//go:noinline
func MkArray() (IArray, []K) {
	s := make([]K, 1)
	return tArray{[2][]K{s}}, s
}

type IKey interface{ Key() int }

type tKey struct{ v map[K]int }

func (tKey) Key() int         { return 1 }
func (x tKey) String() string { return fmt.Sprint(x.v) }

//lean:trusted
//go:noinline
func MkKey() (IKey, map[K]int) {
	s := map[K]int{}
	return tKey{s}, s
}

type IPointer interface{ Pointer() int }

type tPointer struct{ v *[1]K }

func (tPointer) Pointer() int     { return 1 }
func (x tPointer) String() string { return fmt.Sprint(x.v) }

//lean:trusted
//go:noinline
func MkPointer() (IPointer, *[1]K) {
	s := new([1]K)
	return tPointer{s}, s
}

type IField interface{ Field() int }

type tText struct{ m map[int]K }

func (x tText) String() string { return fmt.Sprint(x.m) }

// tField has no String. fmt calls the one of X.
type tField struct{ X tText }

func (tField) Field() int { return 1 }

//lean:trusted
//go:noinline
func MkField() (IField, map[int]K) {
	s := map[int]K{}
	return tField{tText{s}}, s
}

type IAssert interface{ Assert() int }

type iw interface{ w() }

// tw has no String, and fmt does not reach m.
type tw struct{ m map[int]K }

func (tw) w() {}

type tAssert struct{ v iw }

func (tAssert) Assert() int { return 1 }
func (x tAssert) String() string {
	if y, ok := x.v.(tw); ok {
		return fmt.Sprint(y.m)
	}
	return ""
}

//lean:trusted
//go:noinline
func MkAssert() (IAssert, map[int]K) {
	s := map[int]K{}
	return tAssert{tw{s}}, s
}
