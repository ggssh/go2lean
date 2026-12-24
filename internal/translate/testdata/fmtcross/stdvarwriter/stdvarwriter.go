// Package stdvarwriter: its init writes io.EOF.
package stdvarwriter

import (
	"io"
)

func init() { io.EOF = X{} }

type X struct{}

func (X) Error() string { return "x" }

func F() int { return 1 }
