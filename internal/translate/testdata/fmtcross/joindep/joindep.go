// Package joindep: another package makes the error of errors.Join, and this one replaces the error inside.
package joindep

import (
	"fmt"

	"example.com/fmtcross/joindepmk"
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
	e := joindepmk.Mk()
	mut(e)
	N = 0
	_ = fmt.Sprint(e)
	return N
}
