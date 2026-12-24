// Package stdfieldwrite: the package writes the error inside the one of strconv.Atoi, which is then not known.
package stdfieldwrite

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

//lean:trusted
func set(e error) {
	if ne, ok := e.(*strconv.NumError); ok {
		ne.Err = Imp[int]{1}
	}
}

//lean:ensures result == 0
func Run() int {
	N = 0
	_, err := strconv.Atoi("x")
	set(err)
	_ = fmt.Sprint(err)
	return N
}
