// Package deferloop has defer statements in a loop. A deferred call adds its
// number to trace, so the result has the order and the number of the calls.
package deferloop

import "os"

var trace int

func step(x int) { trace = trace*31 + x }

func must(x int) {
	if x < 0 {
		panic("neg")
	}
}

func exit(x int) {
	if x%7 == 0 {
		os.Exit(x&3 + 1)
	}
}

func each(xs []int) {
	for _, x := range xs {
		defer step(x)
	}
}

func Each(xs []int) int {
	trace = 1
	each(xs)
	return trace
}

// mixed has defers before, in and after two loops, one in a block, and returns
// in and between them.
func mixed(xs []int, k int) int {
	defer step(1)
	if k%3 == 0 {
		for i, x := range xs {
			if x%5 == 0 {
				return i
			}
			defer step(x + 2)
		}
		if k%2 == 0 {
			return -1
		}
	} else {
		defer step(3)
	}
	defer step(4)
	//lean:decreases 5 - i
	for i := 0; i < 5; i++ {
		if i == k%6 {
			defer step(5)
		}
		if i == k%7 {
			break
		}
		for _, x := range xs {
			if x < 0 {
				return i
			}
			defer step(x * i)
		}
		defer step(i)
	}
	defer step(6)
	return len(xs)
}

func Mixed(xs []int, k int) (int, int) {
	trace = 1
	r := mixed(xs, k)
	return r, trace
}

// Args has the arguments of the defer statement, not of the return.
func args(xs []int, k int) (n int) {
	for range xs {
		n += k
		defer step(n)
	}
	n = 100
	return n
}

func Args(xs []int, k int) (int, int) {
	trace = 1
	n := args(xs, k)
	return n, trace
}

// First panics or exits: the last call decides.
func First(xs []int) int {
	for i, x := range xs {
		if i%2 == 0 {
			defer must(x)
		} else {
			defer exit(x)
		}
	}
	return len(xs)
}

// Words has a loop over a string, in a switch.
func words(s string, k int) {
	switch k % 2 {
	case 0:
		for i, r := range s {
			defer step(int(r) + i)
		}
	default:
		defer step(9)
	}
}

func Words(s string, k int) int {
	trace = 1
	words(s, k)
	return trace
}
