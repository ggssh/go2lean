// Package stdvarstar: the package writes a variable of the standard library through the pointer that it holds.
package stdvarstar

import (
	"fmt"
	"io"
	"net/http"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

func init() { *http.DefaultClient = http.Client{} }

//lean:ensures result == 0
func Run() int {

	N = 0
	err := io.EOF
	_ = fmt.Sprint(err)
	return N
}
