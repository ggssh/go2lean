// Package mystrconv is in the directory strconv of the module, with a
// sentinel and an error type named as those of strconv (issue #776).
package mystrconv

import (
	"errors"
	"strconv"
)

// ErrSyntax is a sentinel of this package.
var ErrSyntax = errors.New("my syntax")

// NumError is an error type of this package, with the fields of
// strconv.NumError: only its identity tells them apart.
type NumError struct {
	Func string
	Num  string
	Err  error
}

func (e *NumError) Error() string { return "my num" }

// Is tells if ErrSyntax is strconv.ErrSyntax: it is not.
//
//lean:ensures result == false
func Is() bool { return errors.Is(ErrSyntax, strconv.ErrSyntax) }

// As tells if errors.As finds a *strconv.NumError in a *NumError: it does
// not.
//
//lean:ensures result == false
func As() bool {
	var err error = &NumError{Func: "f", Num: "1", Err: ErrSyntax}
	var ne *strconv.NumError
	return errors.As(err, &ne)
}
