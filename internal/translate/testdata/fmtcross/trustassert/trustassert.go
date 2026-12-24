// Package trustassert has an error type that gets memory only from a type
// assertion with two results, whose type is not the error type (issue #912).
package trustassert

import "example.com/fmtcross/depgive"

type my []int

func (my) Error() string { return "" }

type jm []int

func (m jm) MarshalJSON() ([]byte, error) {
	var x my
	var y any = []int(m)
	x, _ = y.([]int)
	return nil, x
}

//lean:trusted
func Mk(s []int) error { s[0] = 1; return depgive.Any(jm(s)) }
