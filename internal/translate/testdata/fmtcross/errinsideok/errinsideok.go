// Package errinsideok is errinside with a pure String: it is accepted. The
// String of depinside.D is pure too, which only the package depinside knows.
package errinsideok

import "example.com/fmtcross/depinside"

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { return "a" }

//lean:trusted
func New() error { return depinside.E{V: A{}} }

//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }
