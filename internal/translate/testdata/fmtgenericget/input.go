// Package fmtgenericget prints a value of a generic type through an interface
// that only an instance of it implements: the result of Get is a type
// parameter.
package fmtgenericget

import "fmt"

var N int

type G[T any] struct{ V T }

func (g G[T]) Get() T { return g.V }

func (G[T]) String() string { N++; return "g" }

type I interface{ Get() int }

//lean:trusted
func New() I { return G[int]{} }

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(New())
	return N
}
