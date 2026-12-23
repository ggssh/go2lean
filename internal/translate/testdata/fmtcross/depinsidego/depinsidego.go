// Package depinsidego has an error whose Error is promoted, and prints only the
// interface of the embedded value.
package depinsidego

import "fmt"

type I interface{ Foo() int }

type inner struct{ z interface{ Zoo() } }

type hidden struct {
	inner
	V []I
}

func (x inner) Error() string { return fmt.Sprint(x.z) }

//lean:trusted
//go:noinline
func Hidden() (error, []I) {
	m := make([]I, 1)
	return hidden{V: m}, m
}
