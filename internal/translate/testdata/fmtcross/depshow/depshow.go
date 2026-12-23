// Package depshow has types with a method that writes a variable, and prints
// values of an interface. No type that it sees is an I or an error and holds
// one of them, so its own fmt guard passes (issue #822).
package depshow

import (
	"errors"
	"fmt"
)

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type GS struct{}

func (GS) GoString() string { N++; return "g" }

type I interface{ Foo() int }

//lean:ensures true
func Show(x I) { fmt.Println(x) }

//lean:trusted
func ShowAny(x any) { fmt.Println(x) }

// ShowErr prints an error with %#v, which calls GoString of its fields.
//
//lean:ensures true
func ShowErr(err error) { fmt.Printf("%#v\n", err) }

//lean:trusted
func ShowUnwrap(err error) { fmt.Printf("%#v\n", errors.Unwrap(err)) }

func Count() int { return N }
