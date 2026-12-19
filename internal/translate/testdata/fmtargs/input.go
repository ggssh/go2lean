package fmtargs

import (
	"errors"
	"fmt"
	"time"
)

// A named type can have a String method, which changes the text.
func Named() string {
	return fmt.Sprint(time.January)
}

// %T prints the dynamic type of the error.
func TypeOfError(err error) error {
	return fmt.Errorf("%T", err)
}

// An extra argument prints its dynamic type.
func Extra(err error) string {
	return fmt.Sprintf("x", err)
}

// %w is not a verb of fmt.Sprintf: it prints the dynamic type.
func WrapInSprintf(err error) string {
	return fmt.Sprintf("%w", err)
}

// %#v prints the dynamic type.
func Sharp(err error) error {
	return fmt.Errorf("%#v", err)
}

// A format that is not a constant.
func NotConstant(f string, err error) error {
	return fmt.Errorf(f, err)
}

// These are permitted.
func Ok(s string, n int, err error) error {
	_ = fmt.Sprint(n, s, err)
	_ = fmt.Sprintf("%5.2v %%", errors.New(s))
	return fmt.Errorf("%q %d: %w", s, n, err)
}

// Other verbs of a []byte, and a named byte slice, are not.
func BytesVerb(b []byte) error {
	return fmt.Errorf("%v", b)
}

type Raw []byte

func (Raw) String() string { return "raw" }

func NamedBytes(r Raw) error {
	return fmt.Errorf("%q", r)
}
