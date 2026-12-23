// Package crossinsideok is crossinside with a pure String, next to a package with
// an error that wraps an error: it is accepted.
package crossinsideok

import (
	"example.com/fmtcross/depinsidemap"
	"example.com/fmtcross/depseespure"
	"example.com/fmtcross/depwraperr"
)

//lean:trusted
func New() error {
	e, m := depinsidemap.Hidden()
	m[1] = depseespure.A{}
	return e
}

//lean:ensures true
func Run() {
	_ = depwraperr.Num()
	depseespure.ShowErr(New())
}
