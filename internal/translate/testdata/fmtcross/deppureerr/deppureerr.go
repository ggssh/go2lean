// Package deppureerr gives an error of a generic type whose Error is pure.
package deppureerr

type w[T any] struct{ X T }

func (w[T]) Error() string { return "w" }

//lean:trusted
//go:noinline
func New() error { return w[int]{} }
