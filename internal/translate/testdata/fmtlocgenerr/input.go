// Package fmtlocgenerr has an Error method that prints an error whose type is
// local to a generic function and has a Format method (issue #844).
package fmtlocgenerr

import "fmt"

var N int

type G[T any] struct{}

func (G[T]) Error() (r T) { return }

type F struct{}

func (F) Format(fmt.State, rune) { N++ }

type E struct{ err error }

func (e E) Error() string { return fmt.Sprintf("%v", e.err) }

//lean:trusted
func mk[T any]() any {
	type L struct {
		G[T]
		F
	}
	return L{}
}

//lean:trusted
func New() E { return E{err: mk[string]().(error)} }

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(New())
	return N
}
