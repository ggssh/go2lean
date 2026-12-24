// Package unwrapext: a package of another module replaces the error inside one of errors.Join.
package unwrapext

import (
	"errors"
	"fmt"

	x "example.org/x/unwrapext"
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
	x.Put[error](e, Imp[int]{1})
	return e
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
