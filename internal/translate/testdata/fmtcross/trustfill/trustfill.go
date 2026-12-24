// Package trustfill has an error with no memory, and gives it in an any to
// another package, which puts the parameter in it (issue #912).
package trustfill

import "example.com/fmtcross/depreflect"

type E struct{ P []int }

func (*E) Error() string { return "" }

//lean:trusted
func Mk(s []int) error { var x any = &E{}; s[0] = 1; depreflect.Fill(x, s); return x.(error) }
