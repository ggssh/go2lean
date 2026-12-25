// Package growsharecallok has calls of functions that are not known or do not
// append, near growsharecallreject (issue #980).
package growsharecallok

import (
	"slices"
	"sort"
	"strings"
)

type P struct{ a, b []int }

type G interface{ size() int }

func (p P) size() int { return len(p.a) }

func two() ([]int, []int) {
	s := []int{1}
	return s, s[:0]
}

func Iface() int {
	x, y := two()
	var g G = P{a: y}
	return x[0]*10 + g.size()
}

type C struct{ n int }

func isOne(c *C) bool { return c.n == 1 }

func apply(f func(*C) bool, c *C) bool { return f(c) }

// Check calls a function that is not known with a pointer to a struct with no
// slice in it.
func Check(cs []*C) bool {
	//lean:invariant true
	for _, c := range cs {
		if !apply(isOne, c) {
			return false
		}
	}
	return true
}

func UseCheck() bool { return Check([]*C{&C{1}, &C{1}}) && !Check([]*C{&C{2}}) }

func Library() int {
	x, y := two()
	ps := []P{{a: y}, {a: x}}
	return slices.IndexFunc(ps, func(p P) bool { return len(p.a) == 1 })*10 + x[0]
}

// Local appends to memory of the literal.
func Local() int {
	x, y := two()
	ps := []P{{a: y}}
	n := slices.IndexFunc(ps, func(p P) bool {
		var out []int
		out = append(out, 1)
		return len(out) > len(p.a)
	})
	return x[0]*10 + n
}

// Ints: the function gets no slice.
func Ints(f func(int) bool) int {
	x, y := two()
	n := slices.IndexFunc(x, f)
	return x[0]*10 + n + len(y)
}

func Names(a []string) int {
	b := a[:len(a)/2]
	if slices.IsSortedFunc(a, func(s, t string) int { return strings.Compare(s, t) }) {
		return len(b)
	}
	return -1
}

func SortedDesc(a []int) bool { return sort.IsSorted(sort.Reverse(sort.IntSlice(a))) }

func MethodValue() int {
	p := P{a: []int{1, 2}}
	f := p.size
	return f()
}

// Literal is the way to write a method value that appends.
func Literal() int {
	p := P{a: []int{1, 2}}
	f := func() int { return p.grown() }
	return f() + p.a[0]
}

func (p P) grown() int { p.a = append(p.a, 5); return len(p.a) }

type D struct{ m map[string]int }

func isEmpty(d *D) bool { return len(d.m) == 0 }

func applyD(f func(*D) bool, d *D) bool { return f(d) }

// CheckMap: the struct has a map with no slice in it.
func CheckMap(ds []*D) bool {
	//lean:invariant true
	for _, d := range ds {
		if !applyD(isEmpty, d) {
			return false
		}
	}
	return true
}

// Short: only a longer name sees an append, and the function gets no slice.
func Short(f func(int) bool) int {
	x, y := two()
	n := slices.IndexFunc(y, f)
	return x[0]*10 + n
}

// Target: the function only reads the target.
func Target() int {
	x, y := two()
	i, _ := slices.BinarySearchFunc([]int{1, 2}, y, func(e int, t []int) int { return e - len(t) })
	return x[0]*10 + i
}

// Elements: the function gets the elements of x, which reach no slice.
func Elements(f func(int, int) int) int {
	x, y := two()
	i, _ := slices.BinarySearchFunc(x, 5, f)
	return x[0]*10 + i + len(y)
}

func (p P) clone() []int { return slices.Clone(p.a) }

// CloneValue: the result of the method value is new.
func CloneValue() int {
	x := []int{1}
	f := P{a: x}.clone
	s := f()
	s[0] = 7
	return x[0]*10 + s[0]
}
