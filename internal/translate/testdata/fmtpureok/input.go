package fmtpureok

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// String and Error methods that are pure, and that the rule of issue #769
// still accepts: a print of another type that is not recursive, a number
// with %d, a loop that counts up to a bound, functions of the standard
// library that only read their arguments, and an Error method that prints
// the error that its receiver wraps (the errors of the model are finite
// trees, so that recursion ends).

type Cents int64

// The usual idiom: %d of a conversion to a type with no String method.
func (c Cents) String() string { return fmt.Sprintf("%d.%02d", int64(c)/100, int64(c)%100) }

type Code int

// Plain %d of a named integer: fmt does not call String.
func (c Code) String() string { return fmt.Sprintf("%d", c) }

type Pt struct{ X, Y int }

func (p Pt) String() string { return "(" + strconv.Itoa(p.X) + "," + strconv.Itoa(p.Y) + ")" }

// A print of another type whose String is pure.
type Line struct{ A, B Pt }

func (l Line) String() string { return fmt.Sprintf("%v-%v", l.A, l.B) }

type List struct{ Items []string }

func (l List) String() string {
	var sb strings.Builder
	for i := 0; i < len(l.Items); i++ {
		sb.WriteString(l.Items[i])
	}
	for i := range 3 {
		fmt.Fprintf(&sb, "%d", i)
	}
	return sb.String() + strings.Join(l.Items, ",")
}

type Raw struct{ Buf []byte }

func (r Raw) String() string { return strconv.Itoa(utf8.RuneCount(r.Buf)) }

type E struct{ Msg string }

func (e E) Error() string {
	err := errors.New(e.Msg)
	if err == nil {
		return ""
	}
	return e.Msg
}

// Wrapped errors: each call goes to the error inside the receiver.
type KeyError struct {
	Key string
	Err error
}

func (e KeyError) Error() string { return fmt.Sprintf("key %q: %v", e.Key, e.Err) }

type PtrError struct{ Err error }

func (e *PtrError) Error() string {
	if e.Err == nil {
		return "ptr"
	}
	return "ptr: " + e.Err.Error()
}

// Two error types that wrap each other.
type XE struct{ Err error }
type YE struct{ Err error }

func (x XE) Error() string { return "x " + fmt.Sprint(x.Err) }
func (y YE) Error() string { return fmt.Sprintf("y %v", y.Err) }

//lean:ensures true
func Show(c Cents, d Code, l Line, s List, r Raw, e E) {
	fmt.Println(c, d, l, s, r, e)
}

//lean:ensures true
func ShowErr(err error) string { return fmt.Sprintf("%v", err) }

//lean:ensures true
func Wrap(k string) string {
	return fmt.Sprintf("%v", KeyError{Key: k, Err: &PtrError{Err: XE{Err: YE{Err: E{Msg: k}}}}})
}
