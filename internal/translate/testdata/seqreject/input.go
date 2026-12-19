package seqreject

import (
	"iter"
	"maps"
	"slices"
)

// A sequence in a variable.
func Keys(m map[int]int) []int {
	seq := maps.Keys(m)
	return slices.Collect(seq)
}

// A sequence of another function.
func Pairs(m map[int]int, s iter.Seq[int]) []int {
	return slices.Sorted(s)
}
