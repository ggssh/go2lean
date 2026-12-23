// Package directivetext has directives with text after them. They are the same
// directives, for each check (issue #890).
package directivetext

import "sort"

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

type w[T any] struct{ X T }

func (w[T]) Foo() int { return 2 }

//lean:trusted the body makes a generic value
func New() I { return w[int]{} }

//lean:trusted the body makes a generic value
func Get[T any]() T { x, _ := any(w[int]{}).(T); return x }

//lean:ensures true
func Use() bool { return Get[I]() == nil }

// Reslice returns 3 in Go.
//
//lean:may_panic the bound can be more than the length
//lean:ensures result == 99
func Reslice() int {
	s := make([]int, 1, 3)
	return len(s[:3])
}

//lean:may_panic the division
//lean:ensures false
func Sort() {
	a := []int{1, 2}
	sort.Slice(a, func(i, j int) bool { return 10/(a[i]-a[j]) < 0 })
}

//lean:may_panic no reason
//lean:requires n >= 0
//lean:decreases n
func Rec(n int) int {
	if n == 0 {
		return 1
	}
	return Rec(n - 1)
}

type E struct{ X int }

//lean:may_panic for zero
func (e E) Error() string {
	if e.X == 0 {
		panic("zero")
	}
	return "e"
}

//lean:ensures true
func Text() string {
	var e error = E{1}
	return e.Error()
}

//lean:trusted the body calls Pong
func Ping(n int) int {
	if n <= 0 {
		return 1
	}
	return Pong(n - 1)
}

//lean:ensures true
func Pong(n int) int { return Ping(n) }
