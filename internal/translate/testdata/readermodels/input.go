package readermodels

import (
	"bytes"
	"io"
	"strings"
)

func Bytes(b *bytes.Buffer) (byte, rune, int, error) {
	c, err := b.ReadByte()
	if err != nil {
		return 0, 0, 0, err
	}
	r, size, err := b.ReadRune()
	return c, r, size, err
}

func Lines(s string) (string, string, error) {
	b := bytes.NewBufferString(s)
	line, err := b.ReadString('\n')
	return line, b.String(), err
}

func Raw(b *bytes.Buffer) ([]byte, error) {
	return b.ReadBytes(',')
}

func Fill(b *bytes.Buffer, p []byte) (int, error) {
	return b.Read(p)
}

func Skip(s string, n int) (string, string) {
	b := bytes.NewBufferString(s)
	head := b.Next(n)
	return string(head), b.String()
}

func Cut(b *bytes.Buffer, n int) {
	b.Truncate(n)
}

func Send(w io.Writer, b *bytes.Buffer) (int64, error) {
	return b.WriteTo(w)
}

func Copy(w io.Writer, b *bytes.Buffer) (int64, error) {
	return io.Copy(w, b)
}

func All(b *bytes.Buffer) ([]byte, error) {
	return io.ReadAll(b)
}

func Fresh(s string) ([]byte, error) {
	return io.ReadAll(strings.NewReader(s))
}

func Own(s string) int {
	b := bytes.NewBuffer([]byte(s))
	return b.Len()
}

func Reader(r *strings.Reader, p []byte) (int, byte, int, int64) {
	n, _ := r.Read(p)
	c, _ := r.ReadByte()
	return n, c, r.Len(), r.Size()
}

func Runes(s string) int {
	r := strings.NewReader(s)
	n := 0
	//lean:decreases r.Len()
	for r.Len() > 0 {
		if _, _, err := r.ReadRune(); err != nil {
			break
		}
		n++
	}
	return n
}

func Bytes2(b []byte) (byte, error) {
	r := bytes.NewReader([]byte("x"))
	return r.ReadByte()
}

func Total(r io.Reader) (int, error) {
	data, err := io.ReadAll(r)
	return len(data), err
}

func Wrapped(s string) (int, error) {
	return Total(strings.NewReader(s))
}
