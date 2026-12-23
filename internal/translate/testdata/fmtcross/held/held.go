// Package held puts a type of its own in each type of depheld, whose String
// prints it: each print call is rejected (issues #870, #877).
package held

import (
	"fmt"

	"example.com/fmtcross/depheld"
)

var N int

type A struct{ X int }

func (A) Bar() int       { return 1 }
func (A) String() string { N++; return "a" }

type JSlice interface{ Slice() int }

//lean:trusted
func NewSlice() JSlice {
	e, v := depheld.MkSlice()
	v[0] = A{}
	return e
}

//lean:ensures true
func PrintSlice() { fmt.Println(NewSlice()) }

type JArray interface{ Array() int }

//lean:trusted
func NewArray() JArray {
	e, v := depheld.MkArray()
	v[0] = A{}
	return e
}

//lean:ensures true
func PrintArray() { fmt.Println(NewArray()) }

type JKey interface{ Key() int }

//lean:trusted
func NewKey() JKey {
	e, v := depheld.MkKey()
	v[A{}] = 1
	return e
}

//lean:ensures true
func PrintKey() { fmt.Println(NewKey()) }

type JPointer interface{ Pointer() int }

//lean:trusted
func NewPointer() JPointer {
	e, v := depheld.MkPointer()
	v[0] = A{}
	return e
}

//lean:ensures true
func PrintPointer() { fmt.Println(NewPointer()) }

type JField interface{ Field() int }

//lean:trusted
func NewField() JField {
	e, v := depheld.MkField()
	v[0] = A{}
	return e
}

//lean:ensures true
func PrintField() { fmt.Println(NewField()) }

type JAssert interface{ Assert() int }

//lean:trusted
func NewAssert() JAssert {
	e, v := depheld.MkAssert()
	v[0] = A{}
	return e
}

//lean:ensures true
func PrintAssert() { fmt.Println(NewAssert()) }
