// Package reachok gives depquiet an error with a pure Error, and with fields
// whose String is not pure: fmt calls that Error, and never the String, so it
// is accepted (issue #822).
package reachok

import "example.com/fmtcross/depquiet"

type Quiet struct{}

func (Quiet) Error() string { return "quiet" }

//lean:trusted
func New() error {
	type Wrap struct {
		Quiet
		V depquiet.A
		W depquiet.I
	}
	return Wrap{W: depquiet.Local()}
}

//lean:ensures true
func Run() { depquiet.ShowErr(New()) }
