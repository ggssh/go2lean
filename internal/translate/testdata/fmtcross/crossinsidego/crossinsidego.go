// Package crossinsidego has an error with a pure Error that prints nothing with an
// effect, and that %#v prints with the GoString of what it holds (issue #882).
package crossinsidego

import (
	"example.com/fmtcross/depinsidego"
	"example.com/fmtcross/depseesgo"
)

type Z struct{}

func (Z) Zoo() {}

//lean:trusted
func New() error {
	e, m := depinsidego.Hidden()
	m[0] = depseesgo.A{}
	return e
}

//lean:ensures true
func Run() { depseesgo.ShowErr(New()) }
