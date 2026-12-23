// Package crossinside gives depsees an error of depinsidemap that holds a
// depsees.A: neither package sees that its Error has an effect (issue #882).
package crossinside

import (
	"example.com/fmtcross/depinsidemap"
	"example.com/fmtcross/depsees"
)

//lean:trusted
func New() error {
	e, m := depinsidemap.Hidden()
	m[1] = depsees.A{}
	return e
}

//lean:ensures true
func Run() { depsees.ShowErr(New()) }
