package fmtpurestd

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// String and Error methods that call a standard library function that
// writes memory of the caller, or calls a function or a method of an
// argument (issue #769): each print is rejected.

// U2 of issue #769: EncodeRune writes b.Buf, which the caller shares.
type B struct{ Buf []byte }

func (b B) String() string {
	utf8.EncodeRune(b.Buf, 'z')
	return "b"
}

//lean:ensures result == 97
func BufRun() int {
	buf := []byte{'a'}
	fmt.Println(B{Buf: buf})
	return int(buf[0])
}

type Ap struct{ Buf []byte }

func (a Ap) String() string { return string(strconv.AppendInt(a.Buf[:0], 7, 10)) }

//lean:ensures true
func PrintAp(a Ap) { fmt.Println(a) }

type Ar struct{ Buf []byte }

func (a Ar) String() string { return string(utf8.AppendRune(a.Buf[:0], 'x')) }

//lean:ensures true
func PrintAr(a Ar) { fmt.Println(a) }

// A function value that the library calls.
var hits int

func upper(r rune) rune {
	hits++
	return r
}

type Mp string

func (m Mp) String() string { return strings.Map(upper, string(m)) }

//lean:ensures true
func PrintMp(m Mp) { fmt.Println(m) }

// errors.Is, As and Unwrap call methods of the dynamic value, and As
// writes through its target.
type Is struct{ Err, Target error }

func (e Is) String() string {
	if errors.Is(e.Err, e.Target) {
		return "unsupported"
	}
	return "is"
}

//lean:ensures true
func PrintIs(e Is) { fmt.Println(e) }

type As struct {
	Err error
	Out *error
}

func (e As) String() string {
	errors.As(e.Err, e.Out)
	return "as"
}

//lean:ensures true
func PrintAs(e As) { fmt.Println(e) }

type Un struct{ Err error }

func (e Un) String() string {
	if errors.Unwrap(e.Err) == nil {
		return "un"
	}
	return "wrapped"
}

//lean:ensures true
func PrintUn(e Un) { fmt.Println(e) }

// A String that prints a value whose String is not pure (not recursive).
type Bad int

func (Bad) String() string {
	hits++
	return "bad"
}

type Good int

func (g Good) String() string { return fmt.Sprintf("good %v", Bad(g)) }

//lean:ensures true
func PrintGood(g Good) { fmt.Println(g) }

// And one whose Format fmt calls.
type F int

func (F) Format(s fmt.State, verb rune) {}

type G int

func (g G) String() string { return fmt.Sprintf("g %v", F(g)) }

//lean:ensures true
func PrintG(g G) { fmt.Println(g) }

// fmt.Fprint to a writer that is not a local strings.Builder calls its
// Write method.
var writes int

type W struct{}

func (w *W) Write(b []byte) (int, error) {
	writes++
	return len(b), nil
}

type Fw struct{}

func (Fw) String() string {
	fmt.Fprint(&W{}, "x")
	return "fw"
}

//lean:ensures result == 0
func PrintFw() int {
	fmt.Println(Fw{})
	return writes
}
