package sortlessmaypanic

import (
	"maps"
	"slices"
	"sort"
)

// Issue #668: the models of the sorts with a less or cmp function call it on
// each pair of elements, (x, x) included, and panic if one call panics. Go
// calls it only on the pairs that it compares. With //lean:may_panic the
// postcondition is proved for the returns only, so a contract could prove
// false: for n = 2, Go calls less(1, 0) only and returns, and the model also
// calls less(1, 1), which divides by 0. The translator rejects each of
// these sorts in a //lean:may_panic function.

//lean:may_panic
//lean:ensures false
func F() {
	a := []int{1, 2}
	sort.Slice(a, func(i, j int) bool { return 10/(a[i]-a[j]) < 0 })
}

//lean:may_panic
func Stable(a []int) {
	sort.SliceStable(a, func(i, j int) bool { return a[i] < a[j] })
}

//lean:may_panic
func SortFunc(a []int) {
	slices.SortFunc(a, func(x, y int) int { return 10 / (x - y) })
}

//lean:may_panic
func SortStableFunc(a []int) {
	slices.SortStableFunc(a, func(x, y int) int { return x - y })
}

//lean:may_panic
func SortedFunc(m map[string]int) []string {
	return slices.SortedFunc(maps.Keys(m), func(x, y string) int { return len(x) - len(y) })
}

// sort.Sort and sort.Stable with a Less method of the package.

type byLen []string

func (b byLen) Len() int           { return len(b) }
func (b byLen) Swap(i, j int)      { b[i], b[j] = b[j], b[i] }
func (b byLen) Less(i, j int) bool { return 10/(len(b[i])-len(b[j])) < 0 }

//lean:may_panic
func SortIface(x []string) { sort.Sort(byLen(x)) }

//lean:may_panic
func StableIface(x []string) { sort.Stable(sort.Reverse(byLen(x))) }

// A function that sorts, without //lean:may_panic: it translates, but a
// //lean:may_panic function that uses it, directly or through another
// function, is rejected.

func SortAll(a []int) {
	sort.Slice(a, func(i, j int) bool { return a[i] < a[j] })
}

func Mid(a []int) { SortAll(a) }

//lean:may_panic
func Wrapper(a []int) { SortAll(a) }

//lean:may_panic
func Chain(a []int) { Mid(a) }

// A sort in a function literal of a //lean:may_panic function.

//lean:may_panic
func InLiteral(a []int) int {
	g := func() int {
		b := slices.Clone(a)
		slices.SortFunc(b, func(x, y int) int { return x - y })
		return b[0]
	}
	return g()
}

// Not rejected: a sort whose Less cannot panic, and a sort that takes no
// function.

//lean:may_panic
func Ints(a []int, s []string) {
	sort.Sort(sort.IntSlice(a))
	sort.Stable(sort.Reverse(sort.StringSlice(s)))
	sort.Ints(a)
	slices.Sort(a)
}
