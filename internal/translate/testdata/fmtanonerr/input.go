// Package fmtanonerr prints an error field in an Error method. The error can be
// a struct with no name that has a Format (issue #819); no named type has the
// methods Error and Format.
package fmtanonerr

import "fmt"

var N int

type E struct{}

func (E) Error() string { return "e" }

type F struct{}

func (F) Format(s fmt.State, v rune) { N++ }

// New gives an error that fmt prints with Format of F.
//
//lean:trusted
func New() error {
	return struct {
		E
		F
	}{}
}

// W is not pure: the error that it prints can be the one of New.
type W struct{ Err error }

func (w W) Error() string { return fmt.Sprintf("w: %v", w.Err) }

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(W{New()})
	return N
}
