// Package state has strings.Builder and bytes.Buffer, for go2lean issue #60.
// A builder or a buffer is a value with methods that write it: a method
// gives the new value to the caller, as a function that writes a slice
// does. Output to a buffer with fmt.Fprintf has the text of fmt.Sprintf,
// which the model does not know.
package state

import (
	"bytes"
	"fmt"
	"strings"
)

// Stars gives n stars.
//
//lean:requires 0 <= n && n <= 1000
//lean:ensures len(result) == n
func Stars(n int) string {
	var b strings.Builder
	//lean:invariant 0 <= i && i <= n && b.Len() == i
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		b.WriteByte('*')
	}
	return b.String()
}

// Quote gives s in double quotes, without escapes.
//
//lean:requires len(s) < 1000
//lean:ensures len(result) == len(s) + 2
func Quote(s string) string {
	var b strings.Builder
	b.WriteString("\"")
	b.WriteString(s)
	b.WriteString("\"")
	return b.String()
}

// Indent gives s with two spaces for each level of depth.
//
//lean:requires 0 <= depth && depth <= 100 && len(s) < 1000
//lean:ensures len(result) == 2*depth + len(s)
func Indent(s string, depth int) string {
	b := new(bytes.Buffer)
	//lean:invariant b != nil && 0 <= i && i <= depth && b.Len() == 2*i
	//lean:decreases depth - i
	for i := 0; i < depth; i++ {
		b.WriteString("  ")
	}
	b.WriteString(s)
	return b.String()
}

// RuneBytes gives the UTF-8 bytes of r.
//
//lean:ensures 1 <= len(result) && len(result) <= 4
func RuneBytes(r rune) []byte {
	var b bytes.Buffer
	b.WriteRune(r)
	return b.Bytes()
}

// Copy gives a copy of p, through a buffer.
//
//lean:requires len(p) < 1000
//lean:ensures result == len(p)
func Copy(p []byte) int {
	var b bytes.Buffer
	n, err := b.Write(p)
	if err != nil {
		return -1
	}
	if n != b.Len() {
		return -2
	}
	return b.Len()
}

// Append writes s to b.
//
//lean:requires b != nil && b.Len() < 1000 && len(s) < 1000
//lean:ensures b.Len() == lean_old(b.Len()) + len(s)
func Append(b *strings.Builder, s string) {
	b.WriteString(s)
}

// Report writes a line to w, with fmt.Fprintf. The text is not in the model.
//
//lean:requires w != nil
//lean:ensures true
//lean:weak the text that fmt.Fprintf writes is not in the model: the contract says that the calls do not panic
func Report(w *bytes.Buffer, name string, n int) {
	fmt.Fprintf(w, "%s: %d\n", name, n)
	fmt.Fprintln(w, "done")
}

// Sink has a buffer in a field.
type Sink struct {
	buf   bytes.Buffer
	lines int
}

// Line writes s and a new line to the sink.
//
//lean:requires s != nil && len(text) < 1000 && s.buf.Len() < 1000 && s.lines < 1000
//lean:ensures s.lines == lean_old(s.lines) + 1 && s.buf.Len() == lean_old(s.buf.Len()) + len(text) + 1
func (s *Sink) Line(text string) {
	s.buf.WriteString(text)
	s.buf.WriteByte('\n')
	s.lines++
}

// Text gives what was written to the sink.
//
//lean:requires s != nil
//lean:ensures len(result) == s.buf.Len()
func (s *Sink) Text() string {
	return s.buf.String()
}

// Reset clears the builder and gives its old text.
//
//lean:requires b != nil
//lean:ensures len(result) == lean_old(b.Len()) && b.Len() == 0
func Reset(b *strings.Builder) string {
	s := b.String()
	b.Reset()
	return s
}

// FromString gives the length of a buffer that starts with s and gets a byte.
//
//lean:requires len(s) < 1000
//lean:ensures result == len(s) + 1
func FromString(s string) int {
	b := bytes.NewBufferString(s)
	b.WriteByte('!')
	return b.Len()
}

// Grow reserves n bytes in a builder. It panics if n is negative or too large.
//
//lean:requires n >= 0 && n < 1099511627776
//lean:ensures len(result) == 0
//lean:weak Grow changes the capacity of the builder, which is not in the model
func Grow(n int) string {
	var b strings.Builder
	b.Grow(n)
	return b.String()
}
