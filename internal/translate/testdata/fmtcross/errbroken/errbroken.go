// Package errbroken calls Error of an error of a package that does not translate
// (issue #859).
package errbroken

import "example.com/fmtcross/depbroken"

//lean:trusted
func New() error { return depbroken.New() }

//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }
