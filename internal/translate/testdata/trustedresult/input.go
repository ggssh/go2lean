// Package trustedresult has //lean:trusted functions that write a slice after
// the return gives it to a named result, or in an Error method (issue #892):
// each one gives the final value of the slice back.
package trustedresult

import "sort"

type my []int

func (m my) Error() string { m[0] = 2; return "" }

//lean:trusted
func Convert(s []int) (r my) { defer func() { r[0] = 2 }(); return my(s) }

//lean:trusted
func Std(s []int) (r []int) { defer func() { r[0] = 2 }(); return sort.IntSlice(s) }

//lean:trusted
func Call(s []int) (r []int) { defer func() { r[0] = 2 }(); return id(s) }

//lean:trusted
func id(s []int) []int { return s }

//lean:trusted
func Pair(s []int) (r []int, n int) { defer func() { r[0] = 2 }(); return pair(s) }

//lean:trusted
func pair(s []int) ([]int, int) { return s, 1 }

//lean:trusted
func Text(s []int) { var e error = my(s); _ = e.Error() }

// Read only reads s.
//
//lean:trusted
func Read(s []int) (n int) { defer func() { n++ }(); return s[0] }
