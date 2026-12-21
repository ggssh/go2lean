// Package lib is a module whose path has no dot (mylib), which the module
// myapp replaces with this directory (issue #658).
package lib

var N int

type T struct{ X int }

func (T) String() string { N++; return "t" }

var V T
