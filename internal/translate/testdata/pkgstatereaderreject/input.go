// Package pkgstatereaderreject has an io.Reader variable that changes, as
// `rander` of google/uuid (issue #489). go2lean rejects it: the model of a
// reader has no identity and no nil, a method of a custom reader can have
// effects, and a function that reads it can panic, which a proof in HeapM
// cannot state yet (Heap.triple_at has no exceptional postcondition).
package pkgstatereaderreject

import (
	"crypto/rand"
	"io"
	"strings"
)

var rander = rand.Reader

var noValue io.Reader

// SetRand makes the variable change.
func SetRand(r io.Reader) {
	rander = r
}

// Nil compares the reader with nil.
func Nil() bool {
	return rander == nil
}

// Call calls a method of the reader.
func Call(p []byte) int {
	n, _ := rander.Read(p)
	return n
}

// Copy gives the reader to another function.
func Copy() io.Reader {
	return rander
}

// Local assigns a reader that the model has no value for.
func Local() {
	rander = strings.NewReader("x")
}

// Other changes the variable with no value.
func Other(r io.Reader) {
	noValue = r
}

// Read reads the reader that SetRand can change: its Read can panic (#593).
func Read(b []byte) error {
	_, err := io.ReadFull(rander, b)
	return err
}
