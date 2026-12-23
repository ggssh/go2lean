// Package deptwofill puts a value in the second interface of a type of deptwo,
// which its importers do not see.
package deptwofill

import "example.com/fmtcross/deptwo"

var N int

type I interface{ Foo() int }

type A struct{}

func (A) Get() int       { return 1 }
func (A) String() string { N++; return "a" }

//lean:trusted
//go:noinline
func New() I { return deptwo.W{E: A{}} }
