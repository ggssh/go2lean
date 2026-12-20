// Package readers has the read methods of bytes.Buffer, strings.Reader and
// bytes.Reader, and io.ReadAll and io.Copy on them, for go2lean issue #60. A
// buffer holds its unread bytes, so each read removes bytes from the front.
package readers

import (
	"bytes"
	"io"
	"strings"
)

// Total reads all of r and gives the number of bytes. An io.Reader that the program
// supplies has no model (its Read can panic, issue #593), so Total is trusted: its
// contract is an assumption, and it may panic.
//
//lean:trusted
//lean:may_panic
//lean:ensures true
func Total(r io.Reader) (int, error) {
	data, err := io.ReadAll(r)
	return len(data), err
}

// ReadAllString gives the text that a new reader of s gives: the same text.
//
//lean:ensures result1 == nil ==> len(result0) == len(s)
func ReadAllString(s string) (string, error) {
	data, err := io.ReadAll(strings.NewReader(s))
	return string(data), err
}

// Drain reads b to its end and gives the number of bytes that it read. The buffer is
// empty after the call.
//
//lean:requires b != nil && b.Len() < 1000
//lean:ensures result >= 0 && result < 1000
func Drain(b *bytes.Buffer) int {
	n := 0
	//lean:invariant b != nil && n >= 0 && n + b.Len() < 1000
	//lean:decreases b.Len()
	for b.Len() > 0 {
		_, err := b.ReadByte()
		if err != nil {
			break
		}
		n++
	}
	return n
}

// Pop removes the first byte of b, and says if there was one.
//
//lean:requires b != nil
//lean:ensures !result1 ==> b.Len() == 0
func Pop(b *bytes.Buffer) (byte, bool) {
	c, err := b.ReadByte()
	if err != nil {
		return 0, false
	}
	return c, true
}

// FirstLine gives the text of s up to the first newline, and the text after it. If s has no
// newline, the first is all of s.
//
//lean:ensures len(result0) + len(result1) <= len(s)
func FirstLine(s string) (string, string) {
	b := bytes.NewBufferString(s)
	line, err := b.ReadString('\n')
	if err != nil {
		return line, ""
	}
	return line[:len(line)-1], b.String()
}

// Take gives the first n bytes of s, or all of s if it is shorter, and the rest.
//
//lean:requires n >= 0
//lean:ensures len(result0) <= n && len(result0) + len(result1) == len(s)
func Take(s string, n int) (string, string) {
	b := bytes.NewBufferString(s)
	head := b.Next(n)
	return string(head), b.String()
}

// Cut keeps the first n unread bytes of b. It panics if n is not in the range of b.
//
//lean:requires b != nil && n >= 0 && n <= b.Len()
//lean:ensures b.Len() == n
func Cut(b *bytes.Buffer, n int) {
	b.Truncate(n)
}

// FirstRune gives the first rune of s, and its size in bytes; the size is 0 if s is empty.
//
//lean:ensures result1 >= 0 && result1 <= 4
func FirstRune(s string) (rune, int) {
	r := strings.NewReader(s)
	c, size, err := r.ReadRune()
	if err != nil {
		return 0, 0
	}
	return c, size
}

// CountRunes gives the number of runes of s, read with a strings.Reader.
//
//lean:requires len(s) < 1000
//lean:ensures result >= 0 && result <= len(s)
func CountRunes(s string) int {
	r := strings.NewReader(s)
	n := 0
	//lean:invariant r != nil && n >= 0 && n + r.Len() <= len(s)
	//lean:decreases r.Len()
	for r.Len() > 0 {
		_, _, err := r.ReadRune()
		if err != nil {
			break
		}
		n++
	}
	return n
}

// Fill reads from r into p, and gives the number of bytes that it read. The bytes of p
// after that number do not change.
//
//lean:requires r != nil
//lean:ensures result >= 0 && result <= len(p)
func Fill(r *strings.Reader, p []byte) int {
	n, _ := r.Read(p)
	return n
}

// Remaining gives the number of unread bytes of r, and the size of the whole text.
//
//lean:requires r != nil
//lean:ensures result0 >= 0
func Remaining(r *strings.Reader) (int, int) {
	return r.Len(), int(r.Size())
}

// Owned gives the number of bytes of a buffer that has the bytes of s.
//
//lean:ensures result == len(s)
func Owned(s string) int {
	b := bytes.NewBuffer([]byte(s))
	return b.Len()
}

// Slurp reads the rest of b, and gives the bytes.
//
//lean:requires b != nil
//lean:ensures true
func Slurp(b *bytes.Buffer) ([]byte, error) {
	return io.ReadAll(b)
}

// Send writes the unread bytes of b to w, and empties b.
//
//lean:requires b != nil
//lean:ensures true
func Send(w io.Writer, b *bytes.Buffer) (int64, error) {
	return io.Copy(w, b)
}

// SendTo is Send with the method of the buffer.
//
//lean:requires b != nil
//lean:ensures true
func SendTo(w io.Writer, b *bytes.Buffer) (int64, error) {
	return b.WriteTo(w)
}

// Peek gives the first byte of s and puts it back, so the buffer still holds all of s.
//
//lean:ensures result1 == (len(s) > 0)
func Peek(s string) (string, bool) {
	b := bytes.NewBufferString(s)
	if _, err := b.ReadByte(); err != nil {
		return b.String(), false
	}
	if err := b.UnreadByte(); err != nil {
		return "", false
	}
	return b.String(), true
}

// Replay runs the operations in ops on a buffer that holds s, one byte of ops for each,
// and gives the bytes left and the number of operations that gave an error: 'b' is
// ReadByte, 'r' ReadRune, 's' ReadString('\n'), 'u' UnreadByte, 'U' UnreadRune,
// 'w' WriteString(""), 'x' WriteByte('x') and 't' Truncate(0).
//
//lean:requires len(s) < 1000 && len(ops) < 1000
//lean:ensures result1 >= 0 && result1 <= len(ops)
func Replay(s string, ops string) (string, int) {
	b := bytes.NewBufferString(s)
	errs := 0
	//lean:invariant b != nil && i >= 0 && i <= len(ops) && errs >= 0 && errs <= i && b.Len() <= len(s) + 127*i
	//lean:decreases len(ops) - i
	for i := 0; i < len(ops); i++ {
		var err error
		switch ops[i] {
		case 'b':
			_, err = b.ReadByte()
		case 'r':
			_, _, err = b.ReadRune()
		case 's':
			_, err = b.ReadString('\n')
		case 'u':
			err = b.UnreadByte()
		case 'U':
			err = b.UnreadRune()
		case 'w':
			b.WriteString("")
		case 'x':
			b.WriteByte('x')
		case 't':
			b.Truncate(0)
		}
		if err != nil {
			errs++
		}
	}
	return b.String(), errs
}

// Flush writes s to w through a bytes.Buffer, and gives the count that WriteTo gives, the
// bytes left in the buffer, and the error. The writer can fail or write less (issue #210):
// then the error is not nil, and the bytes not written stay in the buffer.
//
//lean:ensures result0 >= 0 && int(result0) + result1 == len(s) && (result2 != nil || result1 == 0)
func Flush(w io.Writer, s string) (int64, int, error) {
	var b bytes.Buffer
	b.WriteString(s)
	n, err := b.WriteTo(w)
	return n, b.Len(), err
}

// ReplayReader runs the operations in ops on a strings.Reader of s, one byte of ops for each: 'b' is ReadByte, 'r' ReadRune, 'u'
// UnreadByte, 'U' UnreadRune, 'S' Seek(0, io.SeekStart), 'E' Seek(-1, io.SeekEnd), 'C'
// Seek(-1, io.SeekCurrent), 'P' Seek(2, io.SeekEnd) (past the end), 'W' Seek(0, 7) (an
// invalid whence) and 'N' Seek(-5, io.SeekStart) (a negative position). It gives the
// unread bytes, the number of operations that gave an error, and the text of the last
// error.
//
//lean:requires len(ops) < 1000
//lean:ensures result1 >= 0 && result1 <= len(ops)
func ReplayReader(s string, ops string) (string, int, string) {
	r := strings.NewReader(s)
	errs := 0
	last := ""
	//lean:invariant r != nil && i >= 0 && i <= len(ops) && errs >= 0 && errs <= i
	//lean:decreases len(ops) - i
	for i := 0; i < len(ops); i++ {
		var err error
		switch ops[i] {
		case 'b':
			_, err = r.ReadByte()
		case 'r':
			_, _, err = r.ReadRune()
		case 'u':
			err = r.UnreadByte()
		case 'U':
			err = r.UnreadRune()
		case 'S':
			_, err = r.Seek(0, io.SeekStart)
		case 'E':
			_, err = r.Seek(-1, io.SeekEnd)
		case 'C':
			_, err = r.Seek(-1, io.SeekCurrent)
		case 'P':
			_, err = r.Seek(2, io.SeekEnd)
		case 'W':
			_, err = r.Seek(0, 7)
		case 'N':
			_, err = r.Seek(-5, io.SeekStart)
		}
		if err != nil {
			errs++
			last = err.Error()
		}
	}
	rest, _ := io.ReadAll(r)
	return string(rest), errs, last
}

// ReplayBytes is ReplayReader on a bytes.Reader.
//
//lean:requires len(ops) < 1000
//lean:ensures result1 >= 0 && result1 <= len(ops)
func ReplayBytes(s string, ops string) (string, int, string) {
	r := bytes.NewReader([]byte(s))
	errs := 0
	last := ""
	//lean:invariant r != nil && i >= 0 && i <= len(ops) && errs >= 0 && errs <= i
	//lean:decreases len(ops) - i
	for i := 0; i < len(ops); i++ {
		var err error
		switch ops[i] {
		case 'b':
			_, err = r.ReadByte()
		case 'r':
			_, _, err = r.ReadRune()
		case 'u':
			err = r.UnreadByte()
		case 'U':
			err = r.UnreadRune()
		case 'S':
			_, err = r.Seek(0, io.SeekStart)
		case 'E':
			_, err = r.Seek(-1, io.SeekEnd)
		case 'C':
			_, err = r.Seek(-1, io.SeekCurrent)
		case 'P':
			_, err = r.Seek(2, io.SeekEnd)
		case 'W':
			_, err = r.Seek(0, 7)
		case 'N':
			_, err = r.Seek(-5, io.SeekStart)
		}
		if err != nil {
			errs++
			last = err.Error()
		}
	}
	rest, _ := io.ReadAll(r)
	return string(rest), errs, last
}

// Window reads n bytes of s from off with ReadAt, which does not move the reader, then the
// rest of the reader with io.Copy to w; it then resets the reader to t and gives what is
// left of it. It gives the count of ReadAt, its error, and the count of the copy.
//
//lean:ensures result0 >= 0 && result0 <= int(n) && result2 >= 0 && result2 <= int64(len(s))
func Window(w io.Writer, s string, off int64, n uint8, t string) (int, error, int64, int) {
	r := strings.NewReader(s)
	p := make([]byte, n)
	k, err := r.ReadAt(p, off)
	c, _ := io.Copy(w, r)
	r.Reset(t)
	return k, err, c, r.Len()
}

// ReadAtBytes is ReadAt on a bytes.Reader of s, after a Reset to a new slice, and then a
// WriteTo to w. It gives the bytes read, the error of ReadAt, and the count of WriteTo.
//
//lean:ensures result2 >= 0 && result2 <= int64(len(s))
func ReadAtBytes(w io.Writer, s string, off int64, n uint8) ([]byte, error, int64) {
	r := bytes.NewReader(nil)
	r.Reset([]byte(s))
	p := make([]byte, n)
	k, err := r.ReadAt(p, off)
	m, _ := r.WriteTo(w)
	return p[:k], err, m
}

// At reads up to n bytes of s from off with ReadAt, on a strings.Reader or, after a Reset, on
// a bytes.Reader. It gives the bytes, the unread count (ReadAt does not change it), and the
// text of the error.
//
//lean:ensures len(result0) <= int(n) && result1 == len(s)
func At(s string, off int64, n uint8, asBytes bool) (string, int, string) {
	p := make([]byte, n)
	var k, left int
	var err error
	if asBytes {
		r := bytes.NewReader([]byte("old"))
		r.Reset([]byte(s))
		k, err = r.ReadAt(p, off)
		left = r.Len()
	} else {
		r := strings.NewReader("old")
		r.Reset(s)
		k, err = r.ReadAt(p, off)
		left = r.Len()
	}
	msg := ""
	if err != nil {
		msg = err.Error()
	}
	return string(p[:k]), left, msg
}
