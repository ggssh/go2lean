package fmtgenericpure

import (
	"fmt"
	"strconv"
)

// A generic type whose String is pure still prints through a type
// parameter (issue #659).
type W[T any] struct{ N int }

func (w W[T]) String() string { return "w" + strconv.Itoa(w.N) }

func show[T any](x T) { fmt.Println(x) }

//lean:ensures true
func Run() { show(W[int]{N: 1}) }

//lean:ensures true
func Direct(w W[string]) { fmt.Println(w) }
