// Package stdvarrange: a range writes io.EOF.
package stdvarrange

import (
	"fmt"
	"io"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

func init() {
	for _, io.EOF = range []error{Imp[int]{1}} {
	}
}

//lean:ensures result == 0
func Run() int {
	N = 0
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
