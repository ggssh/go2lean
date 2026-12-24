// Package joincall: a trusted function replaces the error inside one of errors.Join.
package joincall

import (
	"errors"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

//lean:trusted
func mut(e error) {
	if u, ok := e.(interface{ Unwrap() []error }); ok {
		u.Unwrap()[0] = Imp[int]{1}
	}
}

//lean:ensures result == 0
func Run() int {
	e := errors.Join(errors.New("a"))
	mut(e)
	N = 0
	if e != nil {
		_ = e.Error()
	}
	return N
}
