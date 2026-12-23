// Package reachunwrap gives depshow an error with nothing to print, and a method that
// gives one that has (issue #822).
package reachunwrap

import "example.com/fmtcross/depshow"

type Err struct{ V depshow.GS }

func (Err) Error() string { return "err" }

type Wrap struct{ N int }

func (Wrap) Error() string { return "wrap" }

//lean:trusted
func (Wrap) Unwrap() error { return Err{} }

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.ShowUnwrap(Wrap{})
	return depshow.Count() - before
}
