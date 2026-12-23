// Package trustedshare calls //lean:trusted functions that go2lean cannot
// follow: the result can share the memory of the argument, and a write can
// reach an inner slice that the caller has (issue #892).
package trustedshare

import "reflect"

//lean:trusted
func Same(s []int) []int { return reflect.ValueOf(s).Interface().([]int) }

//lean:trusted
func Deep(g [][]int) { func(r []int) { r[0] = 2 }(g[0]) }

//lean:requires len(s) > 0
func Result(s []int) int {
	r := Same(s)
	r[0] = 7
	return s[0]
}

//lean:requires len(g) > 0
func Inner(g [][]int) int {
	r := g[0]
	Deep(g)
	return r[0]
}
