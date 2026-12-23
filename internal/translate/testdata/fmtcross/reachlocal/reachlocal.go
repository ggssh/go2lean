// Package reachlocal is reachnamed with a type that is local to a function.
package reachlocal

import "example.com/fmtcross/depshow"

type Quiet struct{}

func (Quiet) Error() string { return "quiet" }

//lean:trusted
func New() error {
	type Err struct {
		Quiet
		V depshow.GS
	}
	return Err{}
}

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.ShowErr(New())
	return depshow.Count() - before
}
