package arrayreadslice

import (
	"encoding/hex"
	"io"
	"os"
)

type UUID [16]byte

func encodeHex(dst []byte, uuid UUID) {
	hex.Encode(dst, uuid[:4])
	dst[8] = '-'
	hex.Encode(dst[9:13], uuid[4:6])
}

func (uuid UUID) String() string {
	var buf [36]byte
	encodeHex(buf[:], uuid)
	return string(buf[:])
}

func Len(r *os.File) (int, error) {
	var a [4]byte
	n, err := io.ReadFull(r, a[:2])
	return n + len(a[2:]), err
}
