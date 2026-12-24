// Package trustederrrecv has //lean:trusted functions that return an error
// whose methods write their receiver (issue #905): two calls of errors.Is can give two
// results, and the model has one.
package trustederrrecv

import "io"

// C is embedded in a local type, so it can be an error with no Error method of
// its own.
type C struct{ n *int }

func (c C) Is(error) bool { *c.n++; return *c.n == 1 }

//lean:trusted
func Embedded() error {
	return struct {
		C
		error
	}{C{new(int)}, io.EOF}
}
