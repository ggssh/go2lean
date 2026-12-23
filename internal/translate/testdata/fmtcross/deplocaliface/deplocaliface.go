// Package deplocaliface gives a value of a type that is local to a function
// (issue #809), whose String method calls Error of an interface: pure for the
// types of this package. An importer can put an error of its own in it (issue
// #731).
package deplocaliface

type I interface{ Foo() int }

type Fixed struct{ N int }

func (f Fixed) Error() string { return "fixed" }

// A has no method Foo, so it is not an I, but the local type is.
type A struct{ Err error }

func (a A) String() string { return a.Err.Error() }

type B struct{}

func (B) Foo() int { return 1 }

//lean:trusted
func New(err error) I {
	type L struct {
		A
		B
	}
	return L{A: A{Err: err}}
}
