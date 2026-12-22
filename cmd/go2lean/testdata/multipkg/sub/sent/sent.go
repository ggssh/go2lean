// Package sent is in a nested directory, sub/sent (issue #776): its
// sentinel is itself, and not the sentinel of another package.
package sent

import (
	"errors"
	"io"
)

// ErrX is a sentinel of this package.
var ErrX = errors.New("x")

// Is tells if ErrX is ErrX: it is.
//
//lean:ensures result == true
func Is() bool { return errors.Is(ErrX, ErrX) }

// NotEOF tells if ErrX is io.EOF: it is not.
//
//lean:ensures result == false
func NotEOF() bool { return errors.Is(ErrX, io.EOF) }
