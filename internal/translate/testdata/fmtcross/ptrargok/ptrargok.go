// Package ptrargok is ptrarg with pure methods.
package ptrargok

import "example.com/fmtcross/depptr"

type P struct{ X int }

func (*P) String() string { return "p" }

//lean:ensures true
func Run() { depptr.Show(P{X: 1}) }
