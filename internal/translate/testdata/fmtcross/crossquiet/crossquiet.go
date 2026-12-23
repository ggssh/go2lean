// Package crossquiet is reachok with an error of a type that only a third
// package sees: it is accepted.
package crossquiet

import (
	"example.com/fmtcross/depquiet"
	"example.com/fmtcross/depwrapquiet"
)

//lean:ensures true
func Run() { depquiet.ShowErr(depwrapquiet.New()) }
