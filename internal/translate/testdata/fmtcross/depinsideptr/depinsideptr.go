// Package depinsideptr is depinsidemap with an Error on the pointer.
package depinsideptr

import "fmt"

type I interface{ Foo() int }

type hidden struct{ m []I }

func (x *hidden) Error() string { return fmt.Sprint(x.m) }

//lean:trusted
//go:noinline
func Hidden() (error, []I) {
	m := make([]I, 1)
	return &hidden{m}, m
}
