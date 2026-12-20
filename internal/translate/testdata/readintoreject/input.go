// Package readintoreject: reads into memory that the model cannot give back
// (issue #141).
package readintoreject

import (
	"io"
	"strings"
)

type S struct{ buf []byte }

// A read into a slice in a struct parameter: the caller's struct shares it.
func Param(r io.Reader, s S) int {
	n, _ := r.Read(s.buf)
	return n
}

func ParamReader(r *strings.Reader, s S) int {
	n, _ := r.Read(s.buf)
	return n
}

// A read into a slice in a copy of a struct: the struct shares it.
func Copy(r io.Reader, s *S) byte {
	t := *s
	r.Read(t.buf)
	return s.buf[0]
}

// A function that reads into its parameter, as a value.
func Fill(r io.Reader, buf []byte) int {
	n, _ := r.Read(buf)
	return n
}

func Value(s string) byte {
	g := Fill
	p := make([]byte, 1)
	g(strings.NewReader(s), p)
	return p[0]
}

// A method that reads into its parameter, called through an interface.
type Filler interface{ Fill(p []byte) int }

type F struct{ s string }

func (f F) Fill(p []byte) int {
	r := strings.NewReader(f.s)
	n, _ := r.Read(p)
	return n
}

func Iface(f Filler) byte {
	p := make([]byte, 1)
	f.Fill(p)
	return p[0]
}
