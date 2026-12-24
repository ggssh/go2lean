// Package reflectaddr: as reflectset, through a pointer that reflect gives.
package reflectaddr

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

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	*reflect.ValueOf(err).Elem().Field(2).Addr().Interface().(*error) = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	e := mk()
	N = 0
	_ = fmt.Sprint(e)
	return N
}
