// Package joinwrapf: a trusted function replaces an error inside one of fmt.Errorf with two %w, and another package prints it.
package joinwrapf

import (
	"errors"
	"fmt"

	"example.com/fmtcross/joinunwrap"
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
	e := fmt.Errorf("%w %w", errors.New("a"), errors.New("b"))
	mut(e)
	N = 0
	joinunwrap.Show(e)
	return N
}
