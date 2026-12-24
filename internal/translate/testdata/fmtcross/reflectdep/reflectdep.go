// Package reflectdep: a package that does not import reflect calls Set of a reflect.Value.
package reflectdep

import (
	"fmt"
	"os"
	"reflect"

	"example.com/fmtcross/reflectdepset"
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
	reflectdepset.Set(reflect.ValueOf(p).Elem().Field(2), reflect.ValueOf(Imp[int]{1}))
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
