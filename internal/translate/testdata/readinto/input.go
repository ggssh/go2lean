// Package readinto: a read into a slice parameter writes it (issue #141).
// Each Fill function gives the new bytes back, and each caller takes them.
package readinto

import (
	"bytes"
	"io"
	"os"
	"strings"
	"unicode/utf8"
)

// A read of a file into the parameter.
func FillFile(f *os.File, buf []byte) int {
	n, _ := f.Read(buf)
	return n
}

func CallFile(f *os.File) byte {
	buf := make([]byte, 1)
	FillFile(f, buf)
	return buf[0]
}

// A read of an io.Reader into a part of the parameter.
func FillPart(r io.Reader, buf []byte) int {
	n, _ := r.Read(buf[1:])
	return n
}

func CallPart(s string) byte {
	buf := make([]byte, 2)
	FillPart(strings.NewReader(s), buf)
	return buf[1]
}

// A read of a strings.Reader and of a bytes.Buffer into a part.
func FillReader(r *strings.Reader, buf []byte) int {
	n, _ := r.Read(buf[1:])
	return n
}

func FillBuffer(b *bytes.Buffer, buf []byte) int {
	n, _ := b.Read(buf[:1])
	return n
}

// A read into a field behind a pointer.
type Box struct{ buf []byte }

func FillBox(r io.Reader, b *Box) int {
	n, _ := r.Read(b.buf)
	return n
}

// A read into a local, and a call of a function that reads into its parameter.
func Local(s string) byte {
	r := strings.NewReader(s)
	buf := make([]byte, 2)
	r.Read(buf[1:])
	FillReader(r, buf)
	return buf[0] + buf[1]
}

// utf8.EncodeRune writes its slice argument too.
func Encode(p []byte, c rune) int {
	return utf8.EncodeRune(p, c)
}

func CallEncode(c rune) byte {
	p := make([]byte, 4)
	Encode(p, c)
	return p[0]
}
