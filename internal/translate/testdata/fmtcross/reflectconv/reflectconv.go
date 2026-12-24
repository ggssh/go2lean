// Package reflectconv: package reflect converts a pointer to an *os.PathError to one to a type of this package.
package reflectconv

import (
	"fmt"
	"os"
	"reflect"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

type my struct {
	Op, Path string
	Err      error
}

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	reflect.ValueOf(p).Convert(reflect.TypeFor[*my]()).Interface().(*my).Err = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
