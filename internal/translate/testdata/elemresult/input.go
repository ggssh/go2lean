// Package elemresult reads the row that slices.MaxFunc or slices.MinFunc
// gives (issue #1024).
package elemresult

import "slices"

func byFirst(a, b []int) int { return a[0] - b[0] }

func Read() (int, int) {
	s := [][]int{{1}, {2, 3}}
	o := slices.MaxFunc(s, byFirst)
	return o[0], len(slices.MinFunc(s, byFirst))
}

func Entries() int {
	m := map[string][]int{"a": {1}, "b": {2}}
	o := slices.MaxFunc([][]int{m["a"], m["b"]}, byFirst)
	return o[0]
}

type item struct{ n int }

// Values: the result is a new value.
func Values() (int, int) {
	s := []item{{1}, {2}}
	o := slices.MaxFunc(s, func(a, b item) int { return a.n - b.n })
	o.n = 7
	return o.n, s[1].n
}
