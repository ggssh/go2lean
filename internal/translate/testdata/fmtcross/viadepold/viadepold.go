// Package viadepold gives a value of a type that is local to a function of
// depold.
package viadepold

import "example.com/fmtcross/depold"

type I interface{ Foo() int }

//lean:trusted
func New() I { return depold.New() }
