// Package arrayreadreject: a read part of an array that stays rejected
// (issue #398): the slice is kept, or the same call writes the array.
package arrayreadreject

import (
	"encoding/hex"
	"io"
	"os"
)

// The slice t is kept across a write of the array.
func Kept(r *os.File) byte {
	var a [4]byte
	t := a[:]
	io.ReadFull(r, a[:])
	return t[0]
}

// One call writes a part and reads another part of the same array.
func Clash(r *os.File) {
	var a [8]byte
	hex.Encode(a[:4], a[4:6])
}

// An array behind a pointer: another name can reach it.
func Ptr(r *os.File, a *[4]byte) string {
	var b [4]byte
	io.ReadFull(r, b[:])
	return string(a[:])
}

// The slice is the result.
func Result(r *os.File) []byte {
	var a [4]byte
	io.ReadFull(r, a[:])
	return a[:2]
}
