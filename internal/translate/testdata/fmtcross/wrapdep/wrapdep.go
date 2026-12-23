// Package wrapdep gives package a a value of wraps.Wrap alone: no type of the
// program that is an error has a method that is not pure, so the error is
// the one of the String method of Wrap itself, which calls Error of an
// interface (issue #731).
package wrapdep

import (
	"example.com/fmtcross/a"
	"example.com/fmtcross/wraps"
)

//lean:ensures result == 4
func Run(w wraps.Wrap) int {
	a.Show(w)
	return a.Twice(2)
}
