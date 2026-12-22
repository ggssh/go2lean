// Package myflag is in the directory flag of the module (issue #776).
package myflag

import (
	"errors"
	"flag"
)

// ErrHelp is a sentinel of this package.
var ErrHelp = errors.New("my help")

// Is tells if ErrHelp is flag.ErrHelp: it is not.
//
//lean:ensures result == false
func Is() bool { return errors.Is(ErrHelp, flag.ErrHelp) }
