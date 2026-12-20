// Package readfulltail reads into a named array with io.ReadFull (issue
// #381). The model does not know the bytes of an io.Reader, so the
// differential test cannot compare them; TestReadFullTail checks the proofs
// instead. The Go Reader contract lets a Read use all of p as scratch space,
// even past the count that it returns, and a slice of an array shares its
// memory with the array. So each contract below that says what a read left
// in the array is false in Go and must not be provable, and the one that
// says what a read did not reach is true and must be provable.
package readfulltail

import (
	"io"
	"os"
)

// Full: a full read can leave any byte in the array. False in Go.
//
//lean:ensures result == 0
func Full(r *os.File) byte {
	var uuid [16]byte
	io.ReadFull(r, uuid[:])
	return uuid[15]
}

// Short: a read that returned nothing (io.EOF) can have used the array as
// scratch. False in Go.
//
//lean:ensures result == 0
func Short(r *os.File) byte {
	var uuid [16]byte
	n, err := io.ReadFull(r, uuid[:])
	if n == 0 && err != nil {
		return uuid[0]
	}
	return 0
}

// Tail: the bytes of the array past the count are not the zeros that the
// array had. False in Go.
//
//lean:ensures result == 0
func Tail(r *os.File) byte {
	var uuid [16]byte
	n, _ := io.ReadFull(r, uuid[:])
	if n < 16 {
		return uuid[15]
	}
	return 0
}

// Read: r.Read of a named array is the same.
//
//lean:ensures result == 0
func Read(r *os.File) byte {
	var a [4]byte
	r.Read(a[:])
	return a[3]
}

// Struct: an array in a struct that is a local variable.
type Holder struct{ id [16]byte }

//lean:ensures result == 0
func Field(r *os.File) byte {
	var h Holder
	io.ReadFull(r, h.id[:])
	return h.id[2]
}

// Outside: the read reaches a[1:3] only, and no other slice of a exists, so
// the other bytes stay zero. True in Go.
//
//lean:ensures result == 0
func Outside(r *os.File) byte {
	var a [4]byte
	io.ReadFull(r, a[1:3])
	return a[0] + a[3]
}
