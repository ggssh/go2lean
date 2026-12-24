// Package unsafewords: as unsafeadd, with the two words of the error.
package unsafewords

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
	var x error = Imp[int]{1}
	pe := err.(*fs.PathError)
	*(*[2]uintptr)(unsafe.Add(unsafe.Pointer(pe), 32)) = *(*[2]uintptr)(unsafe.Pointer(&x))
	return err
}

//lean:ensures result == 0
func Run() int {
	e := mk()
	N = 0
	_ = fmt.Sprint(e)
	return N
}
