// Package viadepbool gives a value of a type that is local to a function of
// depbool.
package viadepbool

import "example.com/fmtcross/depbool"

type I interface{ Foo() int }

//lean:trusted
func New() I { return depbool.New() }
