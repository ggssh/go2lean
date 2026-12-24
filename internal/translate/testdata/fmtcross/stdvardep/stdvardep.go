// Package stdvardep: a package that this one imports writes io.EOF.
package stdvardep

import (
	"fmt"
	"io"

	"example.com/fmtcross/stdvarwriter"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

//lean:trusted
func g() int { return stdvarwriter.F() }

//lean:ensures result == 0
func Run() int {
	N = 0
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
