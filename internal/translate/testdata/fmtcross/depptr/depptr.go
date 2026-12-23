// Package depptr makes a pointer to a value of a type argument, and prints it.
package depptr

import "fmt"

type Box[T any] struct {
	P *T
	Q int
}

//lean:ensures true
func Show[T any](x T) { fmt.Println(new(T)) }

//lean:ensures true
func ShowBox[T any](x T) { fmt.Println(Box[T]{P: new(T)}) }
