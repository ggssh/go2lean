// Package iface has a String method that calls Error of an error. The only
// type of this package that is an error has a pure method, but a package
// that imports this one can have another, which this package does not see:
// so for the importers the method is not pure (issue #731).
package iface

import (
	"fmt"
	"strconv"
)

// Fixed is the error type of this package.
type Fixed struct{ N int }

func (f Fixed) Error() string { return strconv.Itoa(f.N) }

// Code calls Error through the interface.
type Code int

func (c Code) String() string {
	var err error = Fixed{N: int(c)}
	return err.Error()
}

// Print prints a Code in this package: its own guard decides Code.String
// with the types that it sees (pure), which is not the result for the
// importers.
func Print(c Code) { fmt.Println(c) }
