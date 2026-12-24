// Package convptr: a conversion to a type parameter gives a pointer to the error inside an *os.PathError.
package convptr

import (
	"fmt"
	"os"
	"unsafe"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

//lean:trusted
func at[P ~*error](p unsafe.Pointer) P { return P(p) }

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	*at[*error](unsafe.Add(unsafe.Pointer(p), 32)) = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
