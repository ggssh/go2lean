// Package pures has a type with the name of a type of package typs, which
// has an alias of it (issue #731).
package pures

import (
	"fmt"
	"strconv"
)

// Code has a pure String method.
type Code int

func (c Code) String() string { return strconv.Itoa(int(c)) }

// Boxed prints a value of a type parameter.
type Boxed[T any] struct{ V T }

func (b Boxed[T]) String() string { return fmt.Sprint(b.V) }
