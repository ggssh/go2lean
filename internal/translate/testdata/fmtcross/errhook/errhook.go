// Package errhook has a generic type whose Error prints an error of another
// package, which holds a value of a type of this one (issue #878).
package errhook

import (
	"fmt"

	"example.com/fmtcross/depinsidemap"
)

var N int

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { N++; return "a" }

type J interface{ Other() int }

type E[T any] struct{ err error }

func (E[T]) Other() int      { return 1 }
func (e E[T]) Error() string { return fmt.Sprint(e.err) }

//lean:trusted
func New() J {
	e, m := depinsidemap.Hidden()
	m[1] = A{}
	return E[int]{e}
}

//lean:ensures true
func Run() { fmt.Println(New()) }
