// Package trustinput calls trusted functions of another package that read an
// input: the calls are inputs in this package too (issue #897).
package trustinput

import (
	"example.com/fmtcross/dephook"
	"example.com/fmtcross/depinput"
)

//lean:ensures true
func Direct() bool { return depinput.Rand() == depinput.Rand() }

//lean:trusted
func Trusted() int { return dephook.Hook() + 1 }

//lean:trusted
func Pure() int { return depinput.Same() + 1 }

//lean:ensures true
func Twice() bool { return Trusted() == Trusted() }
