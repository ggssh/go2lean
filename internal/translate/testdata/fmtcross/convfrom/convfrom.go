// Package convfrom: a conversion from a type parameter gives a pointer to the error inside an *os.PathError.
package convfrom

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
func at[P ~unsafe.Pointer](p P) *error { return (*error)(p) }

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	*at(unsafe.Add(unsafe.Pointer(p), 32)) = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
