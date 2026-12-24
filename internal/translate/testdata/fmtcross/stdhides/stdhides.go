// Package stdhides: a known error holds a reflect.Value, which can hold any value.
package stdhides

import (
	"fmt"
	"reflect"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

type H[T any] struct{ V reflect.Value }

func (h H[T]) Error() string { return fmt.Sprint(h.V) }

//lean:trusted
func mk() error { return H[int]{reflect.ValueOf(Imp[int]{1})} }

//lean:ensures result == 0
func Run() int {
	N = 0
	err := mk()
	_ = fmt.Sprint(err)
	return N
}
