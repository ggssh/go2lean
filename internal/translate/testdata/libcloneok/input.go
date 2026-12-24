package p

import (
	"maps"
	"slices"
)

// Elements that are values: a copy shares nothing, and == compares them.
func Ints(a []int) int {
	b := slices.Clone(a)
	b[0] = 3
	return a[0]
}

func Strings(a, b []string) bool {
	return slices.Equal(a, b) || slices.Contains(a, "x") || slices.Index(b, "y") > 0
}

func Compact(a []string) []string { return slices.Compact(a) }

type P struct {
	X int
	S string
}

func Structs(a, b []P) bool { return slices.Equal(a, b) }

func Concat(a, b []int) []int { return slices.Concat(a, b) }

func Repeat(a []string) []string { return slices.Repeat(a, 2) }

func Maps(a, b map[string]int) bool { return maps.Equal(a, b) && len(maps.Clone(a)) == 1 }

func Errs(a []error) []error { return slices.Clone(a) }

func Collect(a []P) []P { return slices.Collect(slices.Values(a)) }

func Sorted(a map[string]P) []P {
	return slices.SortedFunc(maps.Values(a), func(x, y P) int { return x.X - y.X })
}
