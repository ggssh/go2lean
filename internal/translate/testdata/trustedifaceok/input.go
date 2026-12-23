// Package trustedifaceok has //lean:trusted functions that take an interface,
// or give a struct that the translated code converts to one: the sum type has
// a case for each value (issue #867).
package trustedifaceok

import "cmp"

type I interface{ Foo() int }

type S struct{ X int }

//lean:ensures result == 1
func (S) Foo() int { return 1 }

type p struct{ X int }

func (*p) Foo() int { return 2 }

//lean:trusted
func New() S { return S{1} }

//lean:trusted
func Err() error { return nil }

//lean:trusted
//lean:ensures result == 1
func Count(x I, xs ...any) int { return 1 }

//lean:trusted
func Read(xs []I, f func() I) {}

//lean:trusted
func Get[T any]() T { var z T; return z }

// Zero uses only Get[int], so I is accepted for its type parameter.
func Zero[T any](x T) int { return Get[int]() }

type L struct {
	Next *L
	X    int
}

//lean:trusted
func List() *L { return nil }

// Trusted uses Get[I] in a body that is not translated.
//
//lean:trusted
func Trusted() int {
	if Get[I]() == nil {
		return 1
	}
	return 2
}

//lean:trusted
func Max[T cmp.Ordered](xs []T) T { return xs[0] }

//lean:trusted
func Take[T any](x T, f func() T) {}

func Kept[T any](x T) T { return x }

//lean:ensures result <= 1
func Run(x I) int {
	if Err() != nil || x == nil {
		return 0
	}
	_ = Get[S]()
	_ = Max([]int{1})
	var y I = New()
	Take(y, func() I { return S{3} })
	_ = Get[func(I)]() == nil
	_ = Zero[I](x) + Trusted()
	if List() != nil {
		return 0
	}
	Read([]I{x, y}, func() I { return S{2} })
	return Kept(x).Foo() * Count(y, 1, "a")
}
