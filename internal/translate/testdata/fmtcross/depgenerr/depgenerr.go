// Package depgenerr gives errors of generic types, which its model does not
// have (issues #856, #859).
package depgenerr

var N int

type w[T any] struct{ X T }

func (w[T]) Error() string { N++; return "w" }

//lean:trusted
//go:noinline
func New() error { return w[int]{} }

func Count() int { return N }
