// Package a is a package of the module myapp, whose path has no dot: it is
// not of the standard library (issue #658).
package a

var N int

type T struct{ X int }

//lean:requires t != nil
func (t *T) String() string { t.X++; return "t" }

type G struct{}

func (G) GoString() string { N++; return "g" }

func Twice(x int) int { return x + x }
