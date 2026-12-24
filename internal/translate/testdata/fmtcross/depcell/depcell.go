// Package depcell has a type that is no error, with a method Is that changes
// the state: a type that embeds it can be an error (issue #905).
package depcell

var N int

func Inc() { N++ }

type Cell[T any] struct{ X T }

func (Cell[T]) Is(error) bool { N++; return false }
