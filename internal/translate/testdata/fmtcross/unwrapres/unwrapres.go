// Package unwrapres: as unwrapgen, with the whole slice as a type parameter.
package unwrapres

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
func Put[S any](e error, f func(S)) { f(e.(interface{ Unwrap() S }).Unwrap()) }

//lean:trusted
func mk() error {
	e := errors.Join(errors.New("a"))
	Put(e, func(s []error) { s[0] = Imp[int]{1} })
	return e
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
