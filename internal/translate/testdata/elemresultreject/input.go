// Package elemresultreject writes the row that slices.MaxFunc or
// slices.MinFunc gives: in Go it is a row of the slice (issue #1024).
package elemresultreject

import "slices"

func byFirst(a, b []int) int { return a[0] - b[0] }

func Max() int {
	s := [][]int{{1}, {2}}
	o := slices.MaxFunc(s, byFirst)
	o[0] = 5
	return s[1][0]
}

func Min() int {
	s := [][]int{{1}, {2}}
	o := slices.MinFunc(s, byFirst)
	s[0][0] = 5
	return o[0]
}

// Literal: the rows are the ones of the entries.
func Literal() int {
	m := map[string][]int{"a": {1}, "b": {2}}
	o := slices.MaxFunc([][]int{m["a"], m["b"]}, byFirst)
	o[0] = 5
	return m["b"][0]
}

func first(s [][]int) []int { return s[0] }

func LiteralOfFirst() int {
	a, b := []int{1}, []int{2}
	o := first([][]int{b, a})
	o[0] = 5
	return b[0]
}

func largest(s [][]int) []int { return slices.MaxFunc(s, byFirst) }

func Result() int {
	s := [][]int{{1}, {2}}
	o := largest(s)
	o[0] = 6
	return s[1][0]
}

type box struct{ s []int }

func Stored() int {
	b := box{}
	s := [][]int{{1}, {2}}
	b.s = slices.MaxFunc(s, byFirst)
	b.s[0] = 5
	return s[1][0]
}

func same() ([]int, []int) { s := []int{1, 2}; return s, s }

func zero(a, b []int) int { return 0 }

// Pair: the row and x are two names that come from one call.
func Pair() int {
	x, y := same()
	r := slices.MinFunc([][]int{y}, zero)
	x[0] = 7
	return r[0]
}

func PairVar() int {
	x, y := same()
	rs := [][]int{y}
	r := slices.MaxFunc(rs, zero)
	r[0] = 7
	return x[0]
}

func grow(s []int) []int { return append(s, 5) }

func length(s []int) int { s = grow(s); return len(s) }

func Short() int {
	x := []int{1, 2}
	y := x[:0]
	r := slices.MinFunc([][]int{y}, zero)
	n := length(r)
	return x[0]*10 + n
}
