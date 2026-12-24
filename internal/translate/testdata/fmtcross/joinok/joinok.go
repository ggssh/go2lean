// Package joinok: nothing writes the errors inside the one of errors.Join, so it is accepted.
package joinok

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

//lean:ensures result == 0
func Run() int {
	e := errors.Join(errors.New("a"))
	N = 0
	_ = fmt.Sprint(e)
	return N
}
