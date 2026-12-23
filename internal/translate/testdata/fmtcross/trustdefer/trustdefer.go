// Package trustdefer defers a //lean:trusted function that changes the state of
// another package: as any call that uses that state, it is an error.
package trustdefer

import "example.com/fmtcross/deptrust"

//lean:trusted
func Hook() { deptrust.Do() }

//lean:ensures true
func Run() { defer Hook() }
