// Package depunseen has an error type that its importers do not see.
package depunseen

import ()

type e[T any] struct{ S []string }

func (e e[T]) Error() string { return e.S[0] }

//go:noinline
func New() error { return e[int]{} }
