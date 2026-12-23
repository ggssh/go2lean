// Package crossinsideptr is crossinside with an Error on the pointer (issue #882).
package crossinsideptr

import (
	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depsees"
)

//lean:trusted
func New() error {
	e, m := depinsideptr.Hidden()
	m[0] = depsees.A{}
	return e
}

//lean:ensures true
func Run() { depsees.ShowErr(New()) }
