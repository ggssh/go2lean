// Package pkgstatereader has an io.Reader that functions change, as the
// source of random bytes of google/uuid (issue #489): the variable is a field
// of the state, and a function assigns it from a source that the model has.
// A read of it (io.ReadFull(rander, b)) is an error until the opaque reader
// results are dispatched (issues #593, #595): the reader can be one that the
// program supplies through SetRand, and its Read can panic.
package pkgstatereader

import (
	"crypto/rand"
	"io"
)

var (
	rander = rand.Reader
	count  int
)

// SetRand changes the source.
//
//lean:ensures true
func SetRand(r io.Reader) {
	rander = r
	count++
}

// Reset gives the default source back.
//
//lean:ensures true
func Reset() {
	rander = rand.Reader
}

// Count reads the other variable of the state.
//
//lean:ensures true
func Count() int {
	return count
}
