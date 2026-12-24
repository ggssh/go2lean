// Package unwrapgen: a generic function gives the slice that a joined error has, as []E.
package unwrapgen

import (
	"errors"
	"fmt"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

//lean:trusted
func parts[E any](e error) []E { return e.(interface{ Unwrap() []E }).Unwrap() }

//lean:trusted
func mk() error {
	e := errors.Join(errors.New("a"))
	parts[error](e)[0] = Imp[int]{1}
	return e
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
