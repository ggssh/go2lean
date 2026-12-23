// Package depinside has error types whose Error prints an interface. It sees no
// type with an effect that can be in one.
package depinside

import "fmt"

type I interface{ Foo() int }

// D is an I with a pure String.
type D struct{}

func (D) Foo() int       { return 1 }
func (D) String() string { return "d" }

type E struct{ V I }

func (x E) Error() string { return fmt.Sprint(x.V) }
