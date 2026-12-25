// Package deferloop has defer statements in a loop: the calls run at the
// return, the last one first (issue #928).
package deferloop

import (
	"bufio"
	"os"
	"strings"
)

//lean:may_panic
func must(x int) {
	if x < 0 {
		panic("neg")
	}
}

//lean:requires x >= 0
//lean:ensures true
func need(x int) {
	if x < 0 {
		panic("neg")
	}
}

//lean:ensures true
func note(x int) {}

//lean:requires forall i int :: 0 <= i && i < len(xs) ==> xs[i] >= 0
//lean:ensures result == len(xs)
func Loop(xs []int) int {
	for _, x := range xs {
		defer need(x)
	}
	return len(xs)
}

//lean:may_panic
//lean:ensures true
func Files(names []string) error {
	for _, n := range names {
		f, err := os.Open(n)
		if err != nil {
			return err
		}
		defer f.Close()
	}
	return nil
}

//lean:ensures true
func Files2(names []string) bool {
	for _, n := range names {
		f, err := os.Open(n)
		if err != nil {
			return false
		}
		defer f.Close()
	}
	return true
}

//lean:ensures true
func Nest(xs []int) int {
	//lean:decreases 9 - i
	for i := 0; i < 9; i++ {
		defer note(i)
		for _, y := range xs {
			if y > i {
				defer note(y)
			}
		}
	}
	return 1
}

//lean:may_panic
//lean:ensures true
func Order(xs []int, lim int) (int, int) {
	defer must(lim)
	n := 0
	//lean:invariant 0 <= i
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		if xs[i] > lim {
			return n, 1
		}
		if xs[i] > 3 {
			defer must(xs[i] - 5)
		}
		for _, y := range xs {
			defer must(y + i)
			n += y
		}
		defer must(xs[i] + 4)
	}
	defer must(n + 2)
	return n, 2
}

// InLoop has the defer in a block in a loop.
//
//lean:may_panic
//lean:ensures true
func InLoop(xs []int) int {
	for _, x := range xs {
		if x > 0 {
			defer must(x - 3)
		}
	}
	return len(xs)
}

// Two has two loops, one in a block, with a defer between them.
//
//lean:may_panic
//lean:requires n >= 0
//lean:ensures true
func Two(xs []int, n int) int {
	if n > 2 {
		for _, x := range xs {
			defer must(x)
		}
	}
	defer must(n)
	for i := range n {
		if i > 5 {
			return i
		}
		defer must(i - 4)
	}
	return n
}

// Runes and Lines use other loops.
//
//lean:may_panic
//lean:ensures true
func Runes(s string) int {
	n := 0
	for _, r := range s {
		defer must(int(r) - 50)
		n++
	}
	return n
}

//lean:may_panic
//lean:ensures true
func Lines(s string) int {
	n := 0
	sc := bufio.NewScanner(strings.NewReader(s))
	for sc.Scan() {
		defer must(len(sc.Text()) - 2)
		n++
	}
	return n
}

// NotedLines must not panic.
//
//lean:ensures true
func NotedLines(s string) int {
	n := 0
	sc := bufio.NewScanner(strings.NewReader(s))
	for sc.Scan() {
		defer note(n)
		n++
	}
	return n
}

// runDefers and DefersOk have the names of the library that the model of a loop
// uses: the model writes them with a prime.
func runDefers(n int) {
	for i := range 3 {
		defer note(i + n)
	}
}

type DefersOk struct{ n int }

func Names(d DefersOk) int {
	for range 2 {
		defer runDefers(d.n)
	}
	return d.n
}
