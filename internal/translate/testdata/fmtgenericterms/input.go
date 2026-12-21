package fmtgenericterms

import "fmt"

var Count int

// Issue #659: an instance of a generic type reaches fmt through a type
// parameter.

// A constraint with type terms.
type U[T any] struct{ V T }

func (u U[T]) String() string { Count++; return "u" }

func showU[T interface{ U[int] | U[string] }](x T) { fmt.Println(x) }

//lean:ensures true
func Terms() { showU(U[int]{}) }
