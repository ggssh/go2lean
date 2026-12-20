package scannerok

import (
	"bufio"
	"bytes"
	"errors"
	"strings"
)

// Lines counts the lines of s and the bytes of their text.
func Lines(s string) (int, int) {
	sc := bufio.NewScanner(strings.NewReader(s))
	n, total := 0, 0
	for sc.Scan() {
		n++
		total += len(sc.Text())
	}
	return n, total
}

// Bytes reads the lines of a new slice.
func Bytes(s string) int {
	sc := bufio.NewScanner(bytes.NewReader([]byte(s)))
	total := 0
	for sc.Scan() {
		total += len(sc.Bytes())
		if string(sc.Bytes()) == "stop" {
			break
		}
	}
	return total
}

// Header gives the first line.
func Header(s string) (string, bool) {
	sc := bufio.NewScanner(strings.NewReader(s))
	if !sc.Scan() {
		return "", false
	}
	return sc.Text(), true
}

// TooLong tells if a line is over the limit.
func TooLong(s string) bool {
	sc := bufio.NewScanner(strings.NewReader(s))
	for sc.Scan() {
	}
	return errors.Is(sc.Err(), bufio.ErrTooLong)
}

// Pairs reads two lines at a time.
func Pairs(s string) int {
	sc := bufio.NewScanner(strings.NewReader(s))
	n := 0
	for sc.Scan() {
		first := sc.Text()
		ok := sc.Scan()
		if ok && sc.Text() == first {
			n++
		}
	}
	return n
}
