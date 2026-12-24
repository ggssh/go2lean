package app

import "io"

type e1 struct{ p []byte }

func (*e1) Error() string { return "" }

// The value of the caller can have a method Read that puts b in an error.
//
//lean:trusted
func Mk[T any](b []byte, x T) (err error) {
	if r, ok := any(x).(io.Reader); ok {
		_, err = io.ReadFull(r, b)
	}
	return err
}
