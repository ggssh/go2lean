// Package fmttuple prints the results of a call with several results,
// fmt.Println(f()): fmt calls the String method of each one, as for an
// argument of its own (issue #808).
package fmttuple

import (
	"fmt"
	"log"
)

var n int

// X has a String method with an effect.
type X int

func (x X) String() string { n++; return "x" }

// B has a String method that is pure.
type B int

func (b B) String() string { return "b" }

type box struct{ V []X }

func pair() (X, int) { return 1, 2 }

func second() (int, X) { return 2, 1 }

func nested() (int, box) { return 2, box{} }

func format() (string, X) { return "%v", 1 }

func formatPure() (string, B) { return "%v", 1 }

func purePair() (B, int) { return 1, 2 }

func gen[T any](x T) (int, T) { return 0, x }

//lean:ensures result == old(n)
func Direct() int {
	fmt.Println(pair())
	return n
}

//lean:ensures result == old(n)
func Second() int {
	log.Println(second())
	return n
}

//lean:ensures result == old(n)
func Nested() int {
	fmt.Println(nested())
	return n
}

//lean:ensures result == old(n)
func Format() int {
	fmt.Printf(format())
	return n
}

//lean:ensures true
func Text() string { return fmt.Sprint(pair()) }

//lean:ensures result == old(n)
func Generic() int {
	fmt.Println(gen(X(1)))
	return n
}

//lean:ensures result == old(n)
func Pure() int {
	fmt.Println(purePair())
	fmt.Println(gen(B(1)))
	fmt.Printf(formatPure())
	return n
}
