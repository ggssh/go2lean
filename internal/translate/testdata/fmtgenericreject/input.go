package fmtgenericreject

import "fmt"

var Count int

// The reproducer of issue #659: an instance of a generic type whose String
// writes a variable reaches fmt through a type parameter.
type W[T any] struct{ V T }

func (w W[T]) String() string { Count++; return "w" }

func show[T any](x T) { fmt.Println(x) }

//lean:requires Count == 0
//lean:ensures result == 0
func Run() int { show(W[int]{V: 1}); return Count }
