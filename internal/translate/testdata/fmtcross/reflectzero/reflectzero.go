// Package reflectzero: an interface of the package has the method SetZero of reflect.Value, which makes the Error of the value panic.
package reflectzero

import (
	"os"
	"reflect"
)

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	any(reflect.ValueOf(p).Elem().Field(2)).(interface{ SetZero() }).SetZero()
	return err
}

type Bad[T any] struct{ x []T }

func (b Bad[T]) Error() string {
	_ = b.x[0]
	return ""
}

//lean:ensures result == 1
func Run() int {
	err := mk()
	if err != nil {
		_ = err.Error()
	}
	return 1
}
