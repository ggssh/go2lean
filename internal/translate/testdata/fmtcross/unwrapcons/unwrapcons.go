// Package unwrapcons: as unwrapgen, with the method of a constraint.
package unwrapcons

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
func parts[E any, T interface{ Unwrap() []E }](e T) []E { return e.Unwrap() }

//lean:trusted
func mk() error {
	e := errors.Join(errors.New("a"))
	parts[error](e.(interface{ Unwrap() []error }))[0] = Imp[int]{1}
	return e
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
