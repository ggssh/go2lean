// Package depstaticpure is depstatic with a pure String, and has a type whose
// String prints an interface.
package depstaticpure

import "fmt"

type A struct{}

func (A) String() string { return "a" }

type J interface{ Zoo() }

type B struct{ v J }

func (b B) String() string { return fmt.Sprint(b.v) }

//go:noinline
func Mk(v J) B { return B{v} }
