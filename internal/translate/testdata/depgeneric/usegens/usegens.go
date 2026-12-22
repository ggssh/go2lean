// Package usegens uses instances of a generic struct of package gens
// (issue #146).
package usegens

import "example.com/depgeneric/gens"

// Flip swaps a pair.
//
//lean:ensures result.Key == p.Val
func Flip(p gens.Pair[int, int]) gens.Pair[int, int] { return gens.Swap(p) }

// Mk makes a pair.
//
//lean:ensures result.Key == k
func Mk(k string, v int) gens.Pair[string, int] { return gens.Pair[string, int]{Key: k, Val: v} }
