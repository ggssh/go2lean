// Package depkeep has functions that keep, or write later, what they get. The
// functions of trustkeep call them in //lean:trusted bodies.
package depkeep

import "sync"

// P can hold a slice of each caller.
var P sync.Pool

type T struct{ X []int }

func Set(p *T, s []int) { func() { p.X = s }() }

func Call(f func([]int), s []int) { f(s) }

func Later(f func([]int), s []int) {
	done := make(chan int)
	go func() { defer close(done); f(s) }()
}

func Each(xs []int, f func(int)) { each(f, xs) }

func each(f func(int), xs []int) {
	g := f
	for _, x := range xs {
		func() { g(x) }()
	}
}
