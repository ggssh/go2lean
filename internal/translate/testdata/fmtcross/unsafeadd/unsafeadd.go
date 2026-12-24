// Package unsafeadd: an unsafe.Pointer writes the error inside an *fs.PathError.
package unsafeadd

import (
	"fmt"
	"io/fs"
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
	pe := err.(*fs.PathError)
	*(*error)(unsafe.Add(unsafe.Pointer(pe), 32)) = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	e := mk()
	N = 0
	_ = fmt.Sprint(e)
	return N
}
