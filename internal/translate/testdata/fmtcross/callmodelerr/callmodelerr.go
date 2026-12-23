// Package callmodelerr calls Error of an error whose type is in the model of its
// package: it is accepted (issue #859).
package callmodelerr

import "example.com/fmtcross/depmodelerr"

//lean:ensures true
func Run() string {
	e := depmodelerr.New(1)
	return e.Error()
}
