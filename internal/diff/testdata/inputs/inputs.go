// Package inputs reads one input two times in a function (issue #138). In Go
// the two calls can give two values, so each contract below (the two values
// are the same) is false in Go. The model of an input is an opaque value of
// a new tick of the world (GoIO), so no proof of these contracts goes
// through: TestInputsDiffer checks that go_verify, with the models unfolded,
// fails on each, and proves that each function does not panic.
package inputs

import (
	"bytes"
	"io"
	"os"
	"time"
)

// SameNow calls time.Now() two times.
//
//lean:ensures result
func SameNow() bool {
	a := time.Now()
	b := time.Now()
	return a.Equal(b)
}

// SameSince calls time.Since(t) two times.
//
//lean:ensures result
func SameSince(t time.Time) bool {
	return time.Since(t) == time.Since(t)
}

// SameRead reads r two times into new buffers.
//
//lean:ensures result
func SameRead(r *os.File) bool {
	p := make([]byte, 8)
	n1, _ := r.Read(p)
	q := make([]byte, 8)
	n2, _ := r.Read(q)
	return n1 == n2
}

// SameFile reads a file before and after a write to it.
//
//lean:ensures result
func SameFile(name string) bool {
	a, _ := os.ReadFile(name)
	if err := os.WriteFile(name, []byte("x"), 0o644); err != nil {
		return true
	}
	b, _ := os.ReadFile(name)
	return len(a) == len(b)
}

// SameClose closes a file two times: Go gives nil, then an error.
//
//lean:ensures result
func SameClose(name string) bool {
	f, err := os.Open(name)
	if err != nil {
		return true
	}
	e1 := f.Close()
	e2 := f.Close()
	return (e1 == nil) == (e2 == nil)
}

func now() time.Time { return time.Now() }

// SameNowCall calls a function that reads the clock two times.
//
//lean:ensures result
func SameNowCall() bool {
	return now().Equal(now())
}

// SameWriteTo writes the same bytes to w two times (issue #210).
//
//lean:ensures result
func SameWriteTo(w io.Writer) bool {
	var b bytes.Buffer
	b.WriteString("x")
	n1, _ := b.WriteTo(w)
	var c bytes.Buffer
	c.WriteString("x")
	n2, _ := c.WriteTo(w)
	return n1 == n2
}

// SameNil compares a slice with nil two times (issue #948). The model does
// not know that an empty slice stays nil or not nil.
//
//lean:ensures result
func SameNil(a []int) bool { return (a == nil) == (a == nil) }
