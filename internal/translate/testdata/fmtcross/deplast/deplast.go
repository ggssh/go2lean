// Package deplast gives errors of the standard library to packages lastok and
// lastbad (issue #1046). Set can write any error with reflect.
package deplast

import (
	"fmt"
	"os"
	"reflect"
)

// Set puts x in the field name of the value that p points to.
func Set(p any, name string, x any) {
	reflect.ValueOf(p).Elem().FieldByName(name).Set(reflect.ValueOf(x))
}

// Open gives an error that no other code has.
func Open(name string) error {
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	defer f.Close()
	return nil
}

// Stat gives an error that no other code has.
func Stat(name string) error {
	_, err := os.Stat(name)
	return err
}

// Check gives no error of the standard library.
func Check(n int) error {
	if n > 9 {
		return fmt.Errorf("%d is too large", n)
	}
	return nil
}

var last error

// Keep gives an error that Last also gives.
func Keep(name string) error {
	_, err := os.Stat(name)
	last = err
	return err
}

func Last() error { return last }
