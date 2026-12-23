// Package typs has types with String and Error methods, which other
// packages give to package a (issue #731): the purity of each method is
// decided in the translation of this package.
package typs

import (
	"fmt"
	"strconv"
	"strings"

	"example.com/fmtcross/pures"
)

// Cents has a pure String method.
type Cents int64

func (c Cents) String() string { return strconv.FormatInt(int64(c), 10) + "c" }

// NotFound has a pure Error method with a pointer receiver.
type NotFound struct{ Key string }

func (e *NotFound) Error() string { return "not found: " + e.Key }

// count is a variable of the package.
var count int

// Counted has a String method that reads a variable of the package.
type Counted int

func (c Counted) String() string { return strconv.Itoa(int(c) + count) }

// Wrap has a String method that calls an interface method: an importer
// can put a value of its own type in it, which this package does not see.
type Wrap struct{ Err error }

func (w Wrap) String() string { return "[" + w.Err.Error() + "]" }

// Printed prints a value in an interface with fmt, which calls its Error
// method: an importer can put a value of its own type in it.
type Printed struct{ Err error }

func (p Printed) String() string { return fmt.Sprintf("[%v]", p.Err) }

// Code reads a variable of the package. Old is an alias of a type with the
// same name in another package, whose String method is pure.
type Code int

func (c Code) String() string { return strconv.Itoa(int(c) + count) }

type Old = pures.Code

// Left has a String method that the model leaves out: it does not
// translate.
type Left string

func (l Left) String() string { return strings.Title(string(l)) }
