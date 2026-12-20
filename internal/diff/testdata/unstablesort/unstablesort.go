// Package unstablesort has an unstable sort whose result depends on the order
// that Go gives to equal keys (issue #521), and a stable one that does not,
// for the test of the coverage of the tie order (issue #441).
package unstablesort

import "sort"

// ByParity sorts by parity only, so the order of the equal keys is up to Go.
//
//lean:ensures true
func ByParity(a []int) []int {
	var b []int
	for _, x := range a {
		b = append(b, x)
	}
	sort.Slice(b, func(i, j int) bool { return b[i]%2 < b[j]%2 })
	return b
}

// ByParityStable is the same sort, and the order of the equal keys is known.
//
//lean:ensures true
func ByParityStable(a []int) []int {
	var b []int
	for _, x := range a {
		b = append(b, x)
	}
	sort.SliceStable(b, func(i, j int) bool { return b[i]%2 < b[j]%2 })
	return b
}
