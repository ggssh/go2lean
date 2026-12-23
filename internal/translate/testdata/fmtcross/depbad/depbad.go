// Package depbad gives values of package typs whose String method is not
// pure to package a: each is an error with the reason (issue #731).
package depbad

import (
	"example.com/fmtcross/a"
	"example.com/fmtcross/iface"
	"example.com/fmtcross/typs"
)

//lean:ensures result == 4
func Run(c typs.Counted, w typs.Wrap, k iface.Code) int {
	a.Show(c)
	a.Show(w)
	a.Show(k)
	return a.Twice(2)
}
