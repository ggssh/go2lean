// Package stdvarlit: as stdvarinit, in a function literal.
package stdvarlit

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

var _ = func() int {
	io.EOF = Imp[int]{1}
	return 0
}()

//lean:ensures result == 0
func Run() int {
	N = 0
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
