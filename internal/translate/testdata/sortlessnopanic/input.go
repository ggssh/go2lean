package sortlessnopanic

import (
	"slices"
	"sort"
)

// Issue #668: without //lean:may_panic, a sort with a less or cmp function
// translates. The proof shows that no call of the less function on two
// elements panics, so no call of Go panics either, and the contract is
// sound.

//lean:ensures len(a) == len(old(a))
func Sort(a []int) {
	sort.Slice(a, func(i, j int) bool { return a[i] < a[j] })
}

func SortFunc(a []int) {
	slices.SortFunc(a, func(x, y int) int { return x - y })
}

func Wrapper(a []int) { Sort(a) }

// A //lean:may_panic function that sorts with no function is fine.

//lean:may_panic
func Ints(a []int) { sort.Ints(a) }
