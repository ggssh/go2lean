// Package depbroken does not translate (F uses unsafe), so there is no model of
// E.
package depbroken

import "unsafe"

var N int

type E struct{ X int }

func (E) Error() string { N++; return "e" }

//lean:ensures true
func F(x *int) int { return *(*int)(unsafe.Pointer(x)) }

func New() error { return E{} }
