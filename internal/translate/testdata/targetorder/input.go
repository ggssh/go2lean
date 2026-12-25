// Package targetorder has assignments with a call in the target and a call in the
// value, where neither changes a variable: Go makes the one of the target first, and
// one can exit, panic, print or read an input (issue #1029).
package targetorder

import (
	"fmt"
	"os"
	"time"
)

//lean:may_panic
func exits(k int) int {
	if k > 5 {
		os.Exit(3)
	}
	return 1
}

//lean:may_panic
func panics(k int) int {
	if k > 3 {
		panic("k")
	}
	return 1
}

// Exit exits for 6: the call of panics is second.
//
//lean:may_panic
func Exit(k int) int {
	a := make([]int, 4)
	a[exits(k)] = panics(k)
	return a[1]
}

//lean:may_panic
func Panic(k int) int {
	a := map[int]int{}
	a[panics(k)] = exits(k)
	return a[1]
}

type row struct{ n [3]int }

//lean:may_panic
func Nested(j, k int) int {
	a := map[int]row{}
	b := []row{{}, {}}
	b[exits(j)].n[panics(k)] = exits(k)
	a[exits(j)] = row{n: [3]int{panics(k)}}
	return a[1].n[0] + b[1].n[1]
}

func say(n int) int { fmt.Println(n); return n & 3 }

// Print prints 1 and then 2.
//
//lean:may_panic
func Print() int {
	a := make([]int, 4)
	a[say(1)] = say(2)
	return a[1]
}

func Env() int {
	a := map[string]string{}
	a[os.Getenv("A")] = os.Getenv("B")
	return len(a)
}

func Clock() int {
	a := map[int64]int64{}
	a[time.Now().Unix()] = time.Now().Unix()
	return len(a)
}

type list struct{ xs []int }

// Field reads an input, and appends to a place without a call.
//
//lean:ensures true
func Field() int {
	l := list{xs: []int{1}}
	l.xs = append(l.xs, int(time.Now().Unix()))
	return len(l.xs)
}
