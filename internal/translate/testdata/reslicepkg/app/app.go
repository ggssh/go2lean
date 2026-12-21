package app

import "example.com/reslicepkg/lib"

//lean:may_panic
//lean:ensures result == 99
func Caller() int {
	s := make([]int, 1, 4)
	return lib.Wrap(s, 3)
}

//lean:may_panic
func Fine(s []int) int { return lib.Whole(s) }

//lean:requires 0 <= n && n <= len(s)
func NoPanic(s []int, n int) int { return lib.Take(s, n) }

//lean:may_panic
func Sorted(a []int) { lib.SortBy(a) }

func SortedNoPanic(a []int) { lib.SortBy(a) }
