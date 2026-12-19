package closurereject

import (
	"slices"
	"sort"
)

// A function literal that changes a variable of the code around it.
func Counter(a []int) int {
	n := 0
	slices.ContainsFunc(a, func(x int) bool { n++; return x > 0 })
	return n
}

// A function literal that uses a variable that changes after it is made.
func Late(a []int) bool {
	t := 1
	f := func(x int) bool { return x > t }
	t = 2
	return f(a[0])
}

// The same, in a loop.
func InLoop(a []int) int {
	t := 0
	n := 0
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		g := func(x int) bool { return x > t }
		if g(a[i]) {
			n++
		}
		t = t + 1
	}
	return n
}

// A function literal that writes its slice parameter.
func WritesParam(a []int) {
	f := func(s []int) { s[0] = 1 }
	f(a)
}

// A function literal that returns a slice that it did not make.
func ReturnsShared(a []int) []int {
	f := func() []int { return a }
	return f()
}

// A recursive function literal: it uses a variable that is assigned after.
func Recursive(n int) int {
	var fact func(int) int
	fact = func(k int) int {
		if k <= 1 {
			return 1
		}
		return k * fact(k-1)
	}
	return fact(n)
}

type P struct{ A int }

// sort.Slice with a function that uses i for something else.
func SortBad(p []P, w []int) {
	sort.Slice(p, func(i, j int) bool { return w[i] < w[j] })
}

// sort.Slice with a function that reads the length of the slice.
func SortLen(p []P) {
	sort.Slice(p, func(i, j int) bool { return len(p) > 0 && p[i].A < p[j].A })
}

// sort.Slice with a function that is not a literal.
func SortVar(p []P) {
	less := func(i, j int) bool { return p[i].A < p[j].A }
	sort.Slice(p, less)
}

// slices.DeleteFunc on a parameter writes the caller's slice.
func DeleteParam(a []int) []int {
	a = slices.DeleteFunc(a, func(x int) bool { return x < 0 })
	return a
}

// Function values in a slice and a map that hold the memory of a
// parameter: the caller can write the slice before it calls them.
type H struct{ F func(int) int }

func InSlice(fs []func() int, a []int) { fs[0] = func() int { return a[0] } }

func InMap(m map[string]func() int, a []int) { m["a"] = func() int { return a[0] } }

// A named function that writes its slice parameter, as a value.
func Zero(a []int) { a[0] = 0 }

func UseZero(a []int) {
	f := Zero
	f(a)
}
