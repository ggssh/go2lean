package slicesshare

import (
	"cmp"
	"maps"
	"slices"
)

// Good uses each function in a form that the translator permits.
func Good(a []int, m map[string]int) int {
	b := slices.Clone(a)
	b = slices.Insert(b, 0, 1)
	b = slices.Delete(b, 0, 1)
	slices.Sort(b)
	slices.Reverse(b)
	n := maps.Clone(m)
	return len(b) + len(n) + cmp.Compare(1, 2) + cmp.Or(0, 3)
}

// InsertParam moves the elements in the caller's memory.
func InsertParam(a []int) int {
	a = slices.Insert(a, 0, 1)
	return len(a)
}

// DeleteParam moves the elements in the caller's memory.
func DeleteParam(a []int) int {
	a = slices.Delete(a, 0, 1)
	return len(a)
}

// NewName keeps two names for memory that can be shared.
func NewName(a []int) int {
	b := slices.Clone(a)
	c := slices.Delete(b, 0, 1)
	return len(c)
}

// InsertOfExpr writes the memory of a through b.
func InsertOfExpr(a []int) int {
	b := a[0:1]
	b = slices.Insert(b, 1, 9)
	return len(b) + a[1]
}

// DeleteOfExpr writes the memory of a through b.
func DeleteOfExpr(a []int) int {
	b := a[0:2]
	b = slices.Delete(b, 0, 1)
	return len(b) + a[1]
}

// SortOfExpr writes the memory of a.
func SortOfExpr(a []int) int {
	b := a[1:]
	slices.Sort(b)
	return a[0]
}

// SortTwice gives the same slice two times. slices.Equal writes neither, so
// the two arguments can share memory (issue #85).
func SortTwice(a []int) bool {
	return slices.Equal(a, a)
}

// Float has no model of its order: NaN is not less than itself or equal.
func Float(a []float64) {
	slices.Sort(a)
}

// add is an append function for p.
func add(p []int, x int) []int {
	return append(p, x)
}

// AddOfExpr writes the memory of a through b, with an append function.
func AddOfExpr(a []int) int {
	b := a[0:1]
	b = add(b, 9)
	return len(b) + a[1]
}

func CompactParam(s []int) []int {
	s = slices.Compact(s)
	return s
}
