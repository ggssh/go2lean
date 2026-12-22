// Package bad reads variables of package lib that are not constants of its
// model: each is an error with the reason.
package bad

import (
	"errors"

	"example.com/depvars/lib"
)

// Hits reads a variable that a function of lib changes.
//
//lean:ensures true
func Hits() int { return lib.Hits }

// Mode reads a variable that another package writes.
//
//lean:ensures true
func Mode() int { return lib.Mode }

// CapOf has a contract that reads a variable of lib that is not a
// constant of its model.
//
//lean:ensures result == lib.Cap
func CapOf() int { return 1 }

// IsW uses a sentinel of lib that another package writes.
//
//lean:ensures true
func IsW(err error) bool { return errors.Is(err, lib.ErrW) }
