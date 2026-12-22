// Package useio uses the sentinel EOF of package myio, which is in the
// directory io of the module: across packages it is still not io.EOF
// (issues #146 and #776).
package useio

import (
	"errors"
	stdio "io"

	myio "example.com/multipkg/io"
)

// Eq tells if myio.EOF is io.EOF: it is not.
//
//lean:ensures result == false
func Eq() bool { return myio.EOF == stdio.EOF }

// Is tells if myio.EOF is io.EOF for errors.Is: it is not.
//
//lean:ensures result == false
func Is() bool { return errors.Is(myio.EOF, stdio.EOF) }
