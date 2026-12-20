// Package opaquereader: reads of an io.Reader that the program supplies are
// rejected (issue #593). Its Read can panic or exit, so a proof that the
// caller returns normally would be false. The reader that panics:
//
//	type boom struct{}
//	func (boom) Read([]byte) (int, error) { panic("boom") }
//	Full(boom{}, make([]byte, 1)) // panics in Go
package opaquereader

import (
	"io"
	"strings"
)

func Full(r io.Reader, buf []byte) (int, error) {
	return io.ReadFull(r, buf)
}

func Discarded(r io.Reader, buf []byte) {
	io.ReadFull(r, buf)
}

func Blank(r io.Reader, buf []byte) {
	_, _ = io.ReadFull(r, buf)
}

func Read(r io.Reader, buf []byte) (int, error) {
	return r.Read(buf)
}

func ReadDiscarded(r io.Reader, buf []byte) {
	r.Read(buf)
}

func ReadBlank(r io.Reader, buf []byte) {
	_, _ = r.Read(buf)
}

func All(r io.Reader) (int, error) {
	b, err := io.ReadAll(r)
	return len(b), err
}

func AllDiscarded(r io.Reader) {
	io.ReadAll(r)
}

func AllBlank(r io.Reader) {
	_, _ = io.ReadAll(r)
}

// Not rejected: new readers whose Read the model knows.
func Fresh(s string) (int, error) {
	b, err := io.ReadAll(strings.NewReader(s))
	return len(b), err
}
