// Package unwrapok: a call of Unwrap() error writes nothing. The fmt guard has no error here: the one of mk is from the check of trusted bodies (issue #905), which does not look which error mk gives.
package unwrapok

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

type u interface{ Unwrap() error }

//lean:trusted
func mk() error {
	e := errors.Join(errors.New("a"))
	if w, ok := e.(u); ok {
		return errors.Join(errors.New(w.Unwrap().Error()))
	}
	return e
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
