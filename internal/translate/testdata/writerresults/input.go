package writerresults

import (
	"fmt"
	"io"
	"log"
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

// Emit drops the results of fmt.Fprint and fmt.Fprintln, with and without
// operands. A writer can panic in Write even for no operands, so each call is an
// outcome in GoIO (#583).
//
//lean:may_panic
func Emit(w io.Writer, x int) {
	fmt.Fprint(w, "x")
	fmt.Fprintln(w, "y", x)
	fmt.Fprint(w)
	fmt.Fprintln(w)
}

// QuietEmit has no contract that allows a panic: the contract has no
// exceptional postcondition, so a proof that the call returns must fail for a
// writer that panics (regression test of #583).
func QuietEmit(w io.Writer) {
	fmt.Fprint(w, "q")
}

// Count uses the results of fmt.Fprintln.
//
//lean:may_panic
func Count(w io.Writer) int {
	n, _ := fmt.Fprintln(w, "z")
	return n
}

// LogTo logs through a logger on w. The writer can panic in Write, so the
// output is an outcome in GoIO (#606).
//
//lean:may_panic
func LogTo(w io.Writer, x int) {
	l := log.New(w, "", 0)
	l.Println("x", x)
	l.Printf("%d", x)
}

// QuietLog has no contract that allows a panic: a proof of normal return
// must fail for a log writer that panics (regression test of #606).
func QuietLog(w io.Writer) {
	log.SetOutput(w)
	log.Print("q")
}

// Abort writes and then exits or panics: the writer can panic first.
//
//lean:may_panic
func Abort(l *log.Logger, x int) {
	if x > 0 {
		l.Fatalf("bad %d", x)
	}
	log.Panicln("neg", x)
}

// WriterOf gives the writer of a logger and of the package.
//
//lean:may_panic
func WriterOf(l *log.Logger) (io.Writer, io.Writer) {
	return l.Writer(), log.Writer()
}
