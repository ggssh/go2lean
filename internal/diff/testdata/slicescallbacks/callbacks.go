// Package slicescallbacks checks observable results of comparison callbacks.
package slicescallbacks

import (
	"cmp"
	"slices"
	"sort"
)

// Ties orders by parity. Both keys occur twice, with different values, so
// preferring the last tied element would change both results.
//
//lean:ensures true
func Ties(x int) (int, int) {
	a := []int{4, 7, x, 2, 3}
	return slices.MinFunc(a, func(a, b int) int { return cmp.Compare(a&1, b&1) }),
		slices.MaxFunc(a, func(a, b int) int { return cmp.Compare(a&1, b&1) })
}

// Compact keeps the first member of each run, even across several duplicates.
//
//lean:ensures true
func Compact(x, y int) []int {
	a := []int{2, 4, 6, x, 3, 5, y, 8, 0}
	a = slices.CompactFunc(a, func(a, b int) bool { return a&1 == b&1 })
	return a
}

// Compare returns the actual comparison result, including values outside ±1.
//
//lean:ensures true
func Compare(a, b []int) (int, bool) {
	c := slices.CompareFunc(a, b, func(x, y int) int { return 17 * cmp.Compare(x, y) })
	e := slices.EqualFunc(a, b, func(x, y int) bool { return x == y })
	return c, e
}

// Search uses opposite comparison directions with the same equal-key run.
//
//lean:ensures true
func Search(x int) (int, bool, int, bool) {
	a := []int{-4, -1, 0, 0, 0, 3, 3, 8}
	i, b := slices.BinarySearchFunc(a, x, func(v, t int) int { return cmp.Compare(v, t) })
	j, c := sort.Find(len(a), func(k int) int { return cmp.Compare(x, a[k]) })
	return i, b, j, c
}

// Descending compares all three sortedness predicates on the same input.
//
//lean:ensures true
func Descending(a []int) (bool, bool, bool) {
	return slices.IsSortedFunc(a, func(x, y int) int { return cmp.Compare(y, x) }),
		sort.SliceIsSorted(a, func(i, j int) bool { return a[j] < a[i] }),
		sort.IsSorted(sort.Reverse(sort.IntSlice(a)))
}

// Extreme includes empty slices, which panic before the first comparison.
//
//lean:ensures true
func Extreme(a []int, largest bool) int {
	if largest {
		return slices.MaxFunc(a, func(x, y int) int { return cmp.Compare(x, y) })
	}
	return slices.MinFunc(a, func(x, y int) int { return cmp.Compare(x, y) })
}
