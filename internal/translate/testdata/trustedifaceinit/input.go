// Package trustedifaceinit uses a //lean:trusted generic function that gives a
// value of its type parameter in an init function and in a function value of a
// package-level variable (issue #867).
package trustedifaceinit

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

var N int

var F = func() bool { return Get[I]() == nil }

func init() {
	if Get[I]() == nil {
		N = 1
	}
}

//lean:trusted
func Get[T any]() T { x, _ := any(&S{1}).(T); return x }

//lean:ensures true
func Run() int {
	if F() {
		return 0
	}
	return N
}
