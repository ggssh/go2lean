// Package trustedappend has //lean:trusted functions that append to a slice
// parameter: a longer slice of the caller sees the write after the end, so
// each one is an error (issue #892), as in a function that go2lean translates.
package trustedappend

import (
	"slices"
	"strconv"
)

//lean:trusted
func Append(s []int) { _ = append(s, 7) }

//lean:trusted
func Assign(s []int) { s = append(s, 7) }

//lean:trusted
func Copy(s []int) { t := s; t = append(t, 7) }

//lean:trusted
func Part(s []int) { _ = append(s[:1], 7) }

//lean:trusted
func Helper(s []int) { add(&s) }

//lean:trusted
func add(s *[]int) { *s = append(*s, 7) }

//lean:trusted
func Std(s []byte) { _ = strconv.AppendInt(s, 7, 10) }

//lean:trusted
func Insert(s []int) { _ = slices.Insert(s, 0, 7) }

//lean:trusted
func Reslice(s []int) { s[:cap(s)][1] = 7 }

//lean:trusted
func Reslice2(s []int) { long(s)[1] = 7 }

func long(s []int) []int { return s[:cap(s)] }

// These are fine.

//lean:trusted
func Clone(s []int) []int { return append([]int(nil), s...) }

//lean:trusted
func Inner(g [][]int) { g[0] = append(g[0], 7) }

type stack struct{ s []int }

//lean:trusted
func (s *stack) Push(x int) { s.s = append(s.s, x) }
