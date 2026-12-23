// Package errinside puts a type of its own inside errors of depinside, whose Error
// prints it (issue #870).
package errinside

import "example.com/fmtcross/depinside"

var N int

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { N++; return "a" }

//lean:trusted
func New() error { return depinside.E{V: A{}} }

//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }
