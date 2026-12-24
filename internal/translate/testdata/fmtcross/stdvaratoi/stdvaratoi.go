// Package stdvaratoi: the error of strconv.Atoi has strconv.ErrSyntax inside.
package stdvaratoi

import (
	"fmt"
	"strconv"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

func init() { strconv.ErrSyntax = Imp[int]{1} }

//lean:ensures result == 0
func Run() int {
	N = 0
	_, err := strconv.Atoi("x")
	_ = fmt.Sprint(err)
	return N
}
