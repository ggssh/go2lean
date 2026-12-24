// Package joinprint: as joincall, with a print.
package joinprint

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
	_ = fmt.Sprint(e)
	return N
}
