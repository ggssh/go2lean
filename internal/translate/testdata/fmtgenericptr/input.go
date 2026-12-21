package fmtgenericptr

import "fmt"

var Count int

// Issue #659: an instance of a generic type reaches fmt through a type
// parameter.
func show[T any](x T) { fmt.Println(x) }

// A pointer receiver.
type P[T any] struct{ V T }

func (p *P[T]) String() string { Count++; return "p" }

//lean:ensures true
func Ptr() { show(&P[int]{}) }
