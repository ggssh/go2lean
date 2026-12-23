// Package trustonly changes the state of another package only in a
// //lean:trusted body.
package trustonly

import "example.com/fmtcross/deptrust"

//lean:trusted
func Hook() { deptrust.Do() }
