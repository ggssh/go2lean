// Package readlost reads a file or an io.Reader into a slice that a caller
// gives (issue #141). The model does not know the bytes of the input, so
// the differential test cannot compare them; TestReadNotLost checks the
// proofs instead. Each contract below (the caller keeps its zero byte) is
// false in Go. Before the fix, the Fill functions did not give the slice
// back, so the caller kept its old bytes in the model, and a proof of each
// contract went through.
package readlost

import (
	"os"
)

// FillFile and Caller are the example of the issue.
func FillFile(f *os.File, buf []byte) int {
	n, _ := f.Read(buf)
	return n
}

//lean:ensures result == 0
func Caller(f *os.File) byte {
	buf := make([]byte, 1)
	FillFile(f, buf)
	return buf[0]
}

// FillReader reads a file as an io.Reader into buf.
func FillReader(r *os.File, buf []byte) int {
	n, _ := r.Read(buf)
	return n
}

//lean:ensures result == 0
func CallerReader(f *os.File) byte {
	buf := make([]byte, 1)
	FillReader(f, buf)
	return buf[0]
}
