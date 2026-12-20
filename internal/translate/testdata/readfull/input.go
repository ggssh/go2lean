package readfull

import (
	"io"
	"strings"
)

func Full(r io.Reader, buf []byte) (int, error) {
	return io.ReadFull(r, buf)
}

func Part(r io.Reader, buf []byte) int {
	n, _ := io.ReadFull(r, buf[2:])
	return n
}

func Fresh(s string) (byte, error) {
	p := make([]byte, 2)
	_, err := io.ReadFull(strings.NewReader(s), p)
	return p[0], err
}

// The array is a variable: the slice a[:] shares its memory, so the read
// writes the array.
func Named(r io.Reader) ([4]byte, int, error) {
	var a [4]byte
	n, err := io.ReadFull(r, a[:])
	return a, n, err
}

func NamedPart(r io.Reader) ([4]byte, error) {
	var a [4]byte
	_, err := io.ReadFull(r, a[1:3])
	return a, err
}

func ReadInto(r io.Reader) ([4]byte, int) {
	var a [4]byte
	n, _ := r.Read(a[:])
	return a, n
}

type Holder struct{ id [16]byte }

func Field(r io.Reader) (Holder, error) {
	var h Holder
	_, err := io.ReadFull(r, h.id[:])
	return h, err
}
