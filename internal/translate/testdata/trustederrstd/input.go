// Package trustederrstd puts a parameter in an error type of the standard
// library in a way that go2lean does not follow (issue #909): the package
// imports a type that has a place for a []byte, and none for a []int.
package trustederrstd

import (
	"fmt"
	"os/exec"
)

//lean:trusted
func Bytes(s []byte) (err error) {
	defer func() { err = fmt.Errorf("%w", recover().(error)) }()
	panic(&exec.ExitError{Stderr: s})
}

// Ints is accepted.
//
//lean:trusted
func Ints(s []int) (err error) {
	defer func() { err = fmt.Errorf("%v", recover()) }()
	panic(s)
}
