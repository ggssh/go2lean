// Package readfullreject: reads into an array that the model cannot give
// back, or that another slice of the same array can see (issue #381).
package readfullreject

import (
	"bytes"
	"io"
	"os"
)

// Two slices of one array: a write through one is seen through the other.
func Two(r *os.File) byte {
	var a [4]byte
	s := a[:2]
	t := a[1:]
	io.ReadFull(r, s)
	return t[0]
}

// The slice outlives the call.
func Later(r *os.File) byte {
	var a [4]byte
	t := a[:]
	io.ReadFull(r, a[:])
	return t[0]
}

// A pointer to an array: another name can reach it.
func Ptr(r *os.File, a *[4]byte) {
	io.ReadFull(r, a[:])
}

// An array in a slice of arrays.
func Elem(r *os.File, xs [][4]byte) {
	io.ReadFull(r, xs[0][:])
}

// An array parameter: the model writes a copy.
func Param(r *os.File, a [4]byte) byte {
	io.ReadFull(r, a[:])
	return a[0]
}

// A named buffer as the reader: the read changes it.
func Buf(b *bytes.Buffer) byte {
	p := make([]byte, 1)
	io.ReadFull(b, p)
	return p[0]
}

// A reader that has no model.
type R struct{}

func (R) Read(p []byte) (int, error) { return 0, io.EOF }

func Own() error {
	p := make([]byte, 1)
	_, err := io.ReadFull(R{}, p)
	return err
}

// The slice of an array that is the result.
func Result(r *os.File) []byte {
	var a [4]byte
	io.ReadFull(r, a[:])
	return a[:]
}
