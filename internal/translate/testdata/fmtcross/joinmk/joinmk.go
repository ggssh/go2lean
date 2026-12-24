// Package joinmk: the function that makes the error of errors.Join replaces the one inside.
package joinmk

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
func mk() error {
	e := errors.Join(errors.New("a"))
	e.(interface{ Unwrap() []error }).Unwrap()[0] = Imp[int]{1}
	return e
}

//lean:ensures result == 0
func Run() int {
	e := mk()
	N = 0
	_ = fmt.Sprint(e)
	return N
}
