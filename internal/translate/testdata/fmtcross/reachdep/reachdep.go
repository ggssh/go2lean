// Package reachdep gives a value of a type that only package depmake sees to
// package depshow (issue #822).
package reachdep

import (
	"example.com/fmtcross/depmake"
	"example.com/fmtcross/depshow"
)

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.Show(depmake.Local())
	return depshow.Count() - before
}
