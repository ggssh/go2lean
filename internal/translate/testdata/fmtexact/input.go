package fmtexact

import (
	"errors"
	"fmt"
)

var ErrEmpty = errors.New("empty")

type CodeError struct{ Code int }

func (e CodeError) Error() string { return fmt.Sprintf("code %d", e.Code) }

// Plain %v of an error, and the literal pattern "key %q: %v", have exact
// models. A nil error prints <nil>.
func Plain(err error) string { return fmt.Sprintf("%v", err) }

func Quoted(key string, err error) string {
	return fmt.Sprintf("key %q: %v", key, err)
}

func QuotedWords(key string) string {
	return fmt.Sprintf("[%q] -> %v!", key, CodeError{Code: 3})
}

func Local(n int) string {
	return fmt.Sprintf("%v", CodeError{Code: n})
}

// Any other form is the opaque model, as before.
func Verb(err error) string { return fmt.Sprintf("%s", err) }

func Flag(err error) string { return fmt.Sprintf("%+v", err) }

func Width(err error) string { return fmt.Sprintf("%10v", err) }

func Prefixed(err error) string { return fmt.Sprintf("error: %v", err) }

func Swapped(key string, err error) string { return fmt.Sprintf("%v %q", err, key) }

func Sentinel() string { return fmt.Sprintf("%v", ErrEmpty) }

type PtrError struct{ Msg string }

//lean:requires e != nil
func (e *PtrError) Error() string { return e.Msg }

func PtrPlain(msg string) string { return fmt.Sprintf("%v", &PtrError{Msg: msg}) }

func PtrQuoted(key, msg string) string {
	return fmt.Sprintf("key %q: %v", key, &PtrError{Msg: msg})
}

func NilPlain() string {
	var err error
	return fmt.Sprintf("%v", err)
}

func NilQuoted(key string) string {
	var err error
	return fmt.Sprintf("key %q: %v", key, err)
}

type KeyError struct {
	Key string
	Err error
}

func (e KeyError) Error() string {
	return fmt.Sprintf("key %q: %v", e.Key, e.Err)
}
