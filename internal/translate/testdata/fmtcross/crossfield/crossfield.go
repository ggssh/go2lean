// Package crossfield gives package depshowfield a value of a type that neither
// package sees, with a value of depshowfield in it (issue #853).
package crossfield

import (
	"example.com/fmtcross/depshowfield"
	"example.com/fmtcross/depwrap"
)

//lean:ensures result == 0
func Run() int {
	before := depshowfield.Count()
	depshowfield.Show(depwrap.Field())
	return depshowfield.Count() - before
}
