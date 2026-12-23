// Package crosserr gives an error of an unexported type of package depunexperr
// to package depshowerr, which does not import depunexperr (issue #857). No
// function is trusted.
package crosserr

import (
	"example.com/fmtcross/depshowerr"
	"example.com/fmtcross/depunexperr"
)

//lean:ensures result == 0
func Run() int {
	before := depunexperr.Count()
	depshowerr.Show(depunexperr.Parse("abcd"))
	return depunexperr.Count() - before
}
