// Package depbox has a generic type with a method that prints its value.
package depbox

import "fmt"

type Box[T any] struct {
	V T
	Q int
}

//lean:ensures true
func (b Box[T]) Show() { fmt.Println(b.V) }
