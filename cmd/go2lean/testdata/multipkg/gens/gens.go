// Package gens has a generic struct, which package usegens uses
// (issue #146).
package gens

// Pair is a pair of values.
type Pair[K comparable, V any] struct {
	Key K
	Val V
}

// Swap swaps a pair of the same type.
//
//lean:ensures result.Key == p.Val && result.Val == p.Key
func Swap[T comparable](p Pair[T, T]) Pair[T, T] { return Pair[T, T]{Key: p.Val, Val: p.Key} }
