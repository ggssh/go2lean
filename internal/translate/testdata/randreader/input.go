package randreader

import (
	"crypto/rand"
	"io"
)

// crypto/rand.Reader is an input: no claim about the bytes is provable.
func New() ([16]byte, error) {
	var u [16]byte
	_, err := io.ReadFull(rand.Reader, u[:])
	return u, err
}

func Read(p []byte) (int, error) {
	return rand.Reader.Read(p)
}

func FromReader(r io.Reader) ([4]byte, error) {
	var u [4]byte
	_, err := io.ReadFull(r, u[:])
	return u, err
}

func Pick() ([4]byte, error) {
	return FromReader(rand.Reader)
}
