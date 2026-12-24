// Package reflectread: package reflect only reads, so the errors of the standard library are still known.
package reflectread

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
	if reflect.ValueOf(err).Elem().Field(2).IsNil() || (*int)(nil) != nil || (*os.PathError)(err.(*os.PathError)) == nil {
		return nil
	}
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
