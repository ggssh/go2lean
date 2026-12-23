// Package handoutok uses the functions of package handout with type arguments
// that are not interfaces, and with one that the function only gives back.
package handoutok

import "example.com/fmtcross/dephandout"

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

//lean:ensures true
func Run() {
	_ = dephandout.Get[S](1)
	_ = dephandout.Via[int]()
	_ = dephandout.Box[int]{}.Get()
	_ = dephandout.Kept[I](S{1})
	dephandout.Each(func() I { return S{1} })
}
