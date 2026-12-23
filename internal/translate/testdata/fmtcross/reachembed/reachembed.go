// Package reachembed is reachnamed with the field in an embedded struct that has an
// unexported name (issues #816, #822).
package reachembed

import "example.com/fmtcross/depshow"

type inner struct{ V depshow.GS }

type quiet struct{}

func (quiet) Error() string { return "quiet" }

//lean:trusted
func New() error {
	return struct {
		quiet
		inner
	}{}
}

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.ShowErr(New())
	return depshow.Count() - before
}
