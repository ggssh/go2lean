// Package reachnamed gives depshow an error whose type depshow does not see: fmt
// calls GoString of its field for %#v (issue #822).
package reachnamed

import "example.com/fmtcross/depshow"

type Err struct{ V depshow.GS }

func (Err) Error() string { return "err" }

//lean:trusted
func New() error { return Err{} }

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.ShowErr(New())
	return depshow.Count() - before
}
