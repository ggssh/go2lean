// Package trustederrinput has a //lean:trusted function that returns an error
// whose Unwrap reads an input (issue #905): two calls of errors.Is can give two
// results, and the model has one.
package trustederrinput

import (
	"errors"
	"io"
	"math/rand"
)

type R struct{ n int }

func (R) Error() string { return "" }

//lean:trusted
func (R) Unwrap() error {
	if rand.Int() > 1 {
		return io.EOF
	}
	return nil
}

//lean:trusted
func Random() error { return R{} }

func Use() bool { return errors.Is(Random(), io.EOF) }
