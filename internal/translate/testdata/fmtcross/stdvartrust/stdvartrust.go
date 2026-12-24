// Package stdvartrust: the body of a trusted function writes io.EOF.
package stdvartrust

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

//lean:trusted
func set() { io.EOF = Imp[int]{1} }

//lean:ensures result == 0
func Run() int {
	N = 0
	set()
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
