// Package fmterrors prints ordinary errors with fmt.Sprintf as the
// translator dispatches it to Std.fmtSprintfError and
// Std.fmtSprintfQuotedError (issue #640): plain %v, and "key %q: %v".
package fmterrors

import (
	"errors"
	"fmt"
	"io"
	"strconv"
)

var ErrEmpty = errors.New("empty")

type CodeError struct {
	Code int
	Msg  string
}

func (e CodeError) Error() string { return "code " + strconv.Itoa(e.Code) + ": " + e.Msg }

type PtrError struct{ Msg string }

//lean:requires e != nil
func (e *PtrError) Error() string { return "ptr " + e.Msg }

// WrapError wraps a sentinel: its text has the text of the error inside.
type WrapError struct {
	Err error
	Tag string
}

func (e WrapError) Error() string { return "wrap: " + e.Tag }

func (e WrapError) Unwrap() error { return e.Err }

// pick gives an error for each i: nil, sentinels, a wrapped one, a value
// type, a pointer type, a standard library error, and the text of s.
func pick(i int, s string) error {
	switch ((i % 9) + 9) % 9 {
	case 0:
		return nil
	case 1:
		return ErrEmpty
	case 2:
		return io.EOF
	case 3:
		return WrapError{Err: ErrEmpty, Tag: s}
	case 4:
		return CodeError{Code: i, Msg: s}
	case 5:
		return &PtrError{Msg: s}
	case 6:
		_, err := strconv.Atoi(s)
		return err
	case 7:
		return errors.New(s)
	default:
		return errors.Join(ErrEmpty, io.EOF)
	}
}

//lean:ensures true
func Plain(i int, s string) string { return fmt.Sprintf("%v", pick(i, s)) }

//lean:ensures true
func Quoted(i int, key string) string {
	return fmt.Sprintf("key %q: %v", key, pick(i, key))
}

//lean:ensures true
func QuotedSurround(i int, key string) string {
	return fmt.Sprintf("<<%q>> -> %v!", key, pick(i, key))
}

//lean:ensures true
func QuotedText(key string) string {
	return fmt.Sprintf("key %q: %v", key, CodeError{Code: 3, Msg: key})
}

//lean:ensures true
func PtrPlain(msg string) string { return fmt.Sprintf("%v", &PtrError{Msg: msg}) }

//lean:ensures true
func NilPlain() string {
	var err error
	return fmt.Sprintf("%v", err)
}

//lean:ensures true
func NilQuoted(key string) string {
	var err error
	return fmt.Sprintf("key %q: %v", key, err)
}

var edgeKeys = []string{
	"", "\"", "\\", "a\"b\\c", "\x00\a\b\f\n\r\t\v\x7f", "\u2028\u2029\u00a0\u200b\ufeff",
	"\xff\xfe", "é世界", "\U0001F600", "\U0010ffff", "\ufffd", "\x1b[0m", "%v %q %%",
}

//lean:ensures true
func QuotedEdge(i, j int) string {
	k := edgeKeys[((j%len(edgeKeys))+len(edgeKeys))%len(edgeKeys)]
	return fmt.Sprintf("key %q: %v", k, pick(i, k))
}
