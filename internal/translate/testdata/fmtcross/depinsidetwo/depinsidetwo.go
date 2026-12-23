// Package depinsidetwo is depinsidemap with an error that holds two interfaces.
package depinsidetwo

import "fmt"

type I interface{ Foo() int }

type hidden struct {
	a interface{ Aaa() }
	m []I
}

func (x hidden) Error() string { return fmt.Sprint(x.m) }

//lean:trusted
//go:noinline
func Hidden() (error, []I) {
	m := make([]I, 1)
	return hidden{nil, m}, m
}
