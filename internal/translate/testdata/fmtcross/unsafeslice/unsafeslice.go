// Package unsafeslice: a slice from the first field of an *os.PathError reaches the error, with no conversion.
package unsafeslice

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

type pair struct {
	s string
	e error
}

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	q := &pair{e: Imp[int]{1}}
	s := unsafe.Slice(&p.Op, 3)
	s[2] = unsafe.Slice(&q.s, 2)[1]
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
