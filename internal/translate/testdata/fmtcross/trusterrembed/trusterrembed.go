// Package trusterrembed has a //lean:trusted function that gives an error whose
// method Is comes from an embedded field with a type of another package, and
// changes the state (issue #905).
package trusterrembed

import (
	"errors"
	"io"

	"example.com/fmtcross/depcell"
)

//lean:trusted
func Mk() error {
	type e struct {
		error
		depcell.Cell[int]
	}
	return e{io.EOF, depcell.Cell[int]{}}
}

func Use() bool { depcell.Inc(); return errors.Is(Mk(), io.EOF) }
