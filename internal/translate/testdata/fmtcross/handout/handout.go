// Package handout gets a value of its interface from the //lean:trusted
// functions of another package, through a type parameter, and gives a value of
// its own type as an interface of the other package (issue #867).
package handout

import "example.com/fmtcross/dephandout"

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

//lean:ensures true
func Run() {
	_ = dephandout.Get[I](1)
	_ = dephandout.Via[I]()
	_ = dephandout.Box[I]{}.Get()
	_ = dephandout.Use(S{1})
	dephandout.Each(func(x I) {})
}
