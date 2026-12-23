// Package crossinsidetwo is crossinside with an error that holds two interfaces: the
// value is in the second one (issue #882).
package crossinsidetwo

import (
	"example.com/fmtcross/depinsidetwo"
	"example.com/fmtcross/depsees"
)

//lean:trusted
func New() error {
	e, m := depinsidetwo.Hidden()
	m[0] = depsees.A{}
	return e
}

//lean:ensures true
func Run() { depsees.ShowErr(New()) }
