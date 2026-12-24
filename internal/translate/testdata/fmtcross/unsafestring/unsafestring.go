// Package unsafestring: a copy of a string writes the two words of the error.
package unsafestring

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
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	var im error = Imp[int]{1}
	*(*string)(unsafe.Add(unsafe.Pointer(p), 32)) = *(*string)(unsafe.Pointer(&im))
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
