package fmtgenericresult

import "fmt"

var Count int

// Issue #659: an instance of a generic type reaches fmt through a type
// parameter.
func show[T any](x T) { fmt.Println(x) }

// A String whose result is a type parameter: R[string] is a fmt.Stringer.
type R[T any] struct{ V T }

func (r R[T]) String() T { Count++; return r.V }

//lean:ensures true
func Result() { show(R[string]{V: "r"}) }
