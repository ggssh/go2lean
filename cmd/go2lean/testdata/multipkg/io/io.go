// Package myio is in the directory io of the module, so its Lean namespace
// is io; its sentinel EOF is still not io.EOF (issue #776).
package myio

import (
	"errors"
	stdio "io"
)

// EOF is a sentinel of this package.
var EOF = errors.New("my EOF")

// Is tells if EOF is io.EOF for errors.Is: it is not.
//
//lean:ensures result == false
func Is() bool { return errors.Is(EOF, stdio.EOF) }

// Eq tells if EOF is io.EOF: it is not.
//
//lean:ensures result == false
func Eq() bool { return EOF == stdio.EOF }
