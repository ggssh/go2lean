// Package stdvarindex: the package writes an element of a variable of the standard library that holds interfaces.
package stdvarindex

import (
	"fmt"
	"image/color"
	"image/color/palette"
	"io"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

func init() { palette.Plan9[0] = color.Black }

//lean:ensures result == 0
func Run() int {

	N = 0
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
