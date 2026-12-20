// Package scanners has the default bufio.Scanner over a new strings.Reader or
// bytes.Reader, and os.IsNotExist of errors that the model knows (issue
// #546). The model knows the whole input, so the differential test compares
// the lines, the tokens that are too long and the errors with Go.
package scanners

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"strings"
)

// Lines counts the lines of s and the bytes of their text.
//
//lean:ensures true
func Lines(s string) (int, int) {
	sc := bufio.NewScanner(strings.NewReader(s))
	n, total := 0, 0
	for sc.Scan() {
		n++
		total += len(sc.Text())
	}
	return n, total
}

// LineBytes reads the lines of a new slice, as bytes and as text.
//
//lean:ensures result0 == result1
func LineBytes(s string) (int, int) {
	sc := bufio.NewScanner(bytes.NewReader([]byte(s)))
	a, b := 0, 0
	//lean:invariant a == b
	for sc.Scan() {
		a += len(sc.Bytes()) + len(string(sc.Bytes()))
		b += 2 * len(sc.Text())
	}
	return a, b
}

// Header gives the first line.
//
//lean:ensures true
func Header(s string) (string, bool) {
	sc := bufio.NewScanner(strings.NewReader(s))
	if !sc.Scan() {
		return "", false
	}
	return sc.Text(), true
}

// Blank counts the lines before the first empty line.
//
//lean:ensures true
func Blank(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	n := 0
	for sc.Scan() {
		if sc.Text() == "" {
			break
		}
		n++
	}
	return n
}

// TooLong tells if the Scanner stopped on a line over the limit, and gives its error text.
//
//lean:ensures true
func TooLong(s string) (bool, string) {
	sc := bufio.NewScanner(strings.NewReader(s))
	for sc.Scan() {
	}
	err := sc.Err()
	if err != nil {
		return errors.Is(err, bufio.ErrTooLong), err.Error()
	}
	return false, ""
}

// Pairs counts equal pairs of consecutive lines. It stops if the second
// scan fails, since there is then no partner to compare.
//
//lean:ensures true
func Pairs(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	n := 0
	for sc.Scan() {
		first := sc.Text()
		if !sc.Scan() {
			break
		}
		if sc.Text() == first {
			n++
		}
	}
	return n
}

// Boundary scans a line of 65534 to 65537 bytes, with no end, with an LF and with a CR LF:
// the limit of the Scanner is 65536 bytes with the end of the line.
//
//lean:may_panic
//lean:requires i >= 0 && i < 12
//lean:ensures true
func Boundary(i int) (int, bool, int) {
	s := strings.Repeat("x", 65534+i%4)
	switch i / 4 {
	case 1:
		s += "\n"
	case 2:
		s += "\r\n"
	}
	sc := bufio.NewScanner(strings.NewReader(s))
	n, total := 0, 0
	for sc.Scan() {
		n++
		total += len(sc.Text())
	}
	return n, sc.Err() != nil, total
}

// NotExist tells for a table of errors that the model knows.
//
//lean:ensures true
func NotExist(i int) bool {
	switch i {
	case 0:
		return os.IsNotExist(os.ErrNotExist)
	case 1:
		return os.IsNotExist(fs.ErrNotExist)
	case 2:
		return os.IsNotExist(fmt.Errorf("open: %w", fs.ErrNotExist))
	case 3:
		return os.IsNotExist(errors.New("not exist"))
	case 4:
		return os.IsNotExist(nil)
	case 5:
		return os.IsNotExist(os.ErrExist)
	}
	return os.IsNotExist(errors.Join(os.ErrNotExist, os.ErrExist))
}

// EveryOther counts successful scans in odd positions. It ignores the second
// scan's result, so the next iteration may retry after ErrTooLong. The first
// scan consumes input and the second cannot increase the remaining length.
//
//lean:ensures true
func EveryOther(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	n := 0
	for sc.Scan() {
		n++
		sc.Scan()
	}
	return n
}
