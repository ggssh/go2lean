// Package mybufio is in the directory bufio of the module (issue #776).
package mybufio

import (
	"bufio"
	"errors"
)

// ErrTooLong is a sentinel of this package.
var ErrTooLong = errors.New("my too long")

// Is tells if ErrTooLong is bufio.ErrTooLong: it is not.
//
//lean:ensures result == false
func Is() bool { return errors.Is(ErrTooLong, bufio.ErrTooLong) }
