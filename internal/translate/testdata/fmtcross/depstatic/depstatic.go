// Package depstatic has a type with a String that writes a variable. It does not
// implement the interfaces of the other packages.
package depstatic

var N int

type A struct{}

func (A) String() string { N++; return "a" }

// P has the String only on the pointer.
type P struct{}

func (*P) String() string { N++; return "p" }
