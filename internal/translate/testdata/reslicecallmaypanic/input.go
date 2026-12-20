package reslicecallmaypanic

import "sort"

// Issue #407: Take is fine without //lean:may_panic (its proof shows that
// n <= len(s), and then Go does not panic either), but a //lean:may_panic
// function that calls it proves a false postcondition: Go returns 3, and
// the model panics (it has no capacity). The translator rejects the call.

//lean:requires 0 <= n && n <= len(s)
//lean:ensures result == n
func Take(s []int, n int) int {
	t := s[:n]
	return len(t)
}

//lean:may_panic
//lean:ensures result == 99
func Caller() int {
	s := make([]int, 1, 4)
	return Take(s, 3)
}

// A chain of calls, and a function that is not called by name.

func Mid(s []int, n int) int { return Take(s, n) }

//lean:may_panic
func Chain(s []int) int { return Mid(s, 3) }

// A method called through an interface, and a function variable.

type I interface{ Cut(n int) int }

type T struct{ s []int }

func (t T) Cut(n int) int { return len(t.s[:n]) }

//lean:may_panic
func ViaInterface(i I) int { return i.Cut(3) }

var cutter = func(s []int, n int) int { return len(s[:n]) }

//lean:may_panic
func ViaVar(s []int) int { return cutter(s, 3) }

// A method that sort.Sort calls.

type byLen [][]int

func (b byLen) Len() int           { return len(b) }
func (b byLen) Swap(i, j int)      { b[i], b[j] = b[j], b[i] }
func (b byLen) Less(i, j int) bool { return len(b[i][:2]) < len(b[j][:2]) }

//lean:may_panic
func Sorted(x [][]int) { sort.Sort(byLen(x)) }

// Not rejected: no //lean:may_panic, so each proof shows that the model does
// not panic, and then Go does not.

//lean:requires 0 <= n && n <= len(s)
func NoPanic(s []int, n int) int { return Take(s, n) }

// Not rejected: the callee uses len(s), 0 or no upper bound.

func Whole(s []int) int { return len(s[1:len(s)]) + len(s[:0]) + len(s[0:]) }

//lean:may_panic
//lean:ensures result >= 0
func Fine(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return Whole(s)
}

// Not a may_panic function, but it reaches Less through sort.Sort, so a
// //lean:may_panic function that calls it is rejected.

func SortAll(x [][]int) { sort.Sort(byLen(x)) }

//lean:may_panic
func ViaSortAll(x [][]int) { SortAll(x) }
