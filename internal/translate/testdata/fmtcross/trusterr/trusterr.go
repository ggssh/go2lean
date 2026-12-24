// Package trusterr has a //lean:trusted function that gives an error of another
// package, whose method Is changes the state (issue #905).
package trusterr

import (
	"errors"
	"io"

	"example.com/fmtcross/depstateerr"
)

//lean:trusted
func Mk() error { return depstateerr.E[int]{} }

func Use() bool { depstateerr.Inc(); return errors.Is(Mk(), io.EOF) }
