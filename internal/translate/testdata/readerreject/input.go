package readerreject

import (
	"bufio"
	"bytes"
	"io"
	"strings"
)

func Own(data []byte) *bytes.Buffer {
	return bytes.NewBuffer(data)
}

func View(data []byte) *bytes.Reader {
	return bytes.NewReader(data)
}

func Share(r *strings.Reader) (int, error) {
	return Total(r)
}

func ShareBuffer(b *bytes.Buffer) (int, error) {
	return Total(b)
}

func Total(r io.Reader) (int, error) {
	data, err := io.ReadAll(r)
	return len(data), err
}

func ReadAt(r *strings.Reader) {
	r.ReadAt(make([]byte, 1), 0)
}

func Capacity(b *bytes.Buffer) int {
	return b.Cap()
}

func Scan(r io.Reader) *bufio.Scanner {
	return bufio.NewScanner(r)
}

func Expr(b *bytes.Buffer) bool {
	c, _ := b.ReadByte()
	return c == 'x' && read(b.ReadByte())
}

func read(c byte, err error) bool { return err == nil }

func Nil() ([]byte, error) {
	return io.ReadAll(nil)
}

func Next(b *bytes.Buffer, n int) []byte {
	return b.Next(n)
}

func Copy(r *strings.Reader, w io.Writer) {
	io.Copy(w, r)
}
