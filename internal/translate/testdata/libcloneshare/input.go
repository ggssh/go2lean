package p

import (
	"maps"
	"slices"
)

// slices.Clone copies the elements as they are: the inner slices of b are
// the inner slices of a. Go returns 3, the model returned 1 (#519).
func Alias() int {
	a := [][]int{{1}}
	b := slices.Clone(a)
	b[0][0] = 3
	return a[0][0]
}

type T struct{ X []int }

func InStruct() int {
	a := []T{{[]int{1}}}
	b := slices.Clone(a)
	b[0].X[0] = 3
	return a[0].X[0]
}

func Bytes(a [][]byte) [][]byte { return slices.Clone(a) }

func Concat(a [][]int) [][]int { return slices.Concat(a, a) }

func Repeat(a [][]int) [][]int { return slices.Repeat(a, 2) }

func Pointers(a []*int) []*int { return slices.Clone(a) }

func Generic[E any](a []E) []E { return slices.Clone(a) }

func Maps(a map[string]*int) map[string]*int { return maps.Clone(a) }

func Collect(a [][]int) [][]int { return slices.Collect(slices.Values(a)) }

// Rows: the type argument of Collect is the element, a slice (issue #1003).
func Rows() int {
	a := [][]int{{1}, {2}}
	b := slices.Collect(slices.Values(a))
	b[0][0] = 7
	return a[0][0]
}

func SortedFunc(a map[string]T) []T {
	return slices.SortedFunc(maps.Values(a), func(x, y T) int { return len(x.X) - len(y.X) })
}

func SortedStable(a [][]int) [][]int {
	return slices.SortedStableFunc(slices.Values(a), func(x, y []int) int { return len(x) - len(y) })
}
