// Package crosswrap is crossinsideok with an error of another package that
// calls Error() of the error that it wraps, which can panic: it is rejected.
package crosswrap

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
