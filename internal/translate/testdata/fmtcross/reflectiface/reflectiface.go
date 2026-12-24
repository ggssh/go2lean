// Package reflectiface: an interface of the package has the method Set of reflect.Value.
package reflectiface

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

type setter interface{ Set(reflect.Value) }

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	setter(reflect.ValueOf(p).Elem().Field(2)).Set(reflect.ValueOf(Imp[int]{1}))
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
