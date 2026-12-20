package writerresults

import (
	"fmt"
	"io"
)

// Put writes a string and gives the count and the error of the write.
//
//lean:may_panic
func Put(w io.Writer, s string) (int, error) {
	n, err := io.WriteString(w, s)
	return n, err
}

// Raw writes bytes.
//
//lean:may_panic
func Raw(w io.Writer, p []byte) int {
	n, err := w.Write(p)
	if err != nil {
		return -1
	}
	return n
}

// Fmt writes a formatted line and drops the results.
//
//lean:may_panic
func Fmt(w io.Writer, x int) {
	fmt.Fprintf(w, "x=%d\n", x)
}

// Both copies and writes: two calls have two outcomes.
//
//lean:may_panic
func Both(w io.Writer, r io.Reader) (int64, int, error) {
	c, err := io.Copy(w, r)
	if err != nil {
		return c, 0, err
	}
	n, err := fmt.Fprintf(w, "%d", c)
	return c, n, err
}

// Quiet has no contract that allows a panic: the proof must fail for a writer
// that panics, so it is not in the examples.
func Quiet(w io.Writer) {
	_, _ = io.WriteString(w, "q")
}
