// Package depstateerr has types with a method that changes its state (issue #905).
package depstateerr

var N int

func Inc() { N++ }

// E is an error.
type E[T any] struct{ X T }

func (E[T]) Error() string { return "" }

func (E[T]) Is(error) bool { N++; return false }
