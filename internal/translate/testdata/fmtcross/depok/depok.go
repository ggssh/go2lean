// Package depok gives values of package typs, whose String and Error
// methods are pure, to package a (issue #731).
package depok

import (
	"example.com/fmtcross/a"
	"example.com/fmtcross/typs"
)

//lean:ensures result == 4
func Run(c typs.Cents) int {
	a.Show(c)
	return a.Twice(2)
}
