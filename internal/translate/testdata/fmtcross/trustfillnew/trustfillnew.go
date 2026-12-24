// Package trustfillnew has only a nil pointer to its error type. Another package
// makes a value of the type with reflect (issue #912).
package trustfillnew

import "example.com/fmtcross/depreflect"

type E struct{ P []int }

func (*E) Error() string { return "" }

//lean:trusted
func Mk(s []int) error { var e *E; var x any = e; s[0] = 1; return depreflect.New(x, s) }
