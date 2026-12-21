package fmtgenericformat

import "fmt"

var Count int

// Issue #659: an instance of a generic type reaches fmt through a type
// parameter.
func show[T any](x T) { fmt.Println(x) }

// Format of a generic type.
type F[T any] struct{ V T }

func (f F[T]) Format(s fmt.State, r rune) { Count++ }

//lean:ensures true
func Formatted() { show(F[int]{}) }
