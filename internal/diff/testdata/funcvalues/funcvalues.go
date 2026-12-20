// Package funcvalues exercises equal keys, early returns and search boundaries.
package funcvalues

import (
	"cmp"
	"slices"
	"sort"
)

// Ties has more elements than the Go insertion-sort cutoff. Distinct
// values with equivalent keys can move relative to one another.
//
//lean:ensures true
func Ties() []int {
	a := []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
	sort.Slice(a, func(i, j int) bool { return a[i]%2 < a[j]%2 })
	return a
}

//lean:ensures true
func TiesFunc() []int {
	a := []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
	slices.SortFunc(a, func(x, y int) int { return cmp.Compare(x%2, y%2) })
	return a
}

//lean:ensures true
func Stable(x, y int) ([]int, []int, []int) {
	a := []int{x, 2, 1, 5, 2, 4, 0, 8, 3, 7, 9, 0, 7, 5, y}
	b := slices.SortedStableFunc(slices.Values(a), func(x, y int) int { return cmp.Compare(x%2, y%2) })
	c := slices.Clone(a)
	slices.SortStableFunc(c, func(x, y int) int { return cmp.Compare(x%2, y%2) })
	sort.SliceStable(a, func(i, j int) bool { return a[i]%2 < a[j]%2 })
	return a, b, c
}

//lean:ensures true
func Search(n, target int) (int, int) {
	return sort.Search(n, func(i int) bool { return i >= target }),
		sort.Search(1<<63-1, func(i int) bool { return i == 1<<63-2 })
}

//lean:ensures true
func Filter(a []int, x int) (int, bool, []int) {
	i := slices.IndexFunc(a, func(v int) bool { return v == x })
	found := slices.ContainsFunc(a, func(v int) bool { return v == x })
	v := slices.Clone(a)
	v = slices.DeleteFunc(v, func(v int) bool { return v == x })
	return i, found, v
}

// Early returns before the predicate can divide by zero.
//
//lean:ensures true
func Early(x int) (int, bool) {
	a := []int{1, 2, 0, x}
	return slices.IndexFunc(a, func(v int) bool { return 2/v == 1 }),
		slices.ContainsFunc(a, func(v int) bool { return 2/v == 1 })
}
