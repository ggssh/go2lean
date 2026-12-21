// A type argument with no argument, and a callback that gives the value to
// package a (issue #667).
package more

import "example.com/fmtcross/a"

var Count int

type W struct{ X int }

func (W) String() string { Count++; return "w" }

//lean:requires Count == 0
//lean:ensures result == 0
func Zero() int { a.PrintZero[W](); return Count }

//lean:requires Count == 0
//lean:ensures result == 0
func Callback() int { a.Call(func() any { return W{} }); return Count }
