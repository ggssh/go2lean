// Package anyq has an any that holds a struct with a field of a package that
// this one does not import. The model side cannot print it, and Go prints "?":
// run-diff reports a difference, not an agreement.
package anyq

import "example.com/multipkg/inner"

// W holds the struct.
type W struct{ D inner.W }

// String gives the text that go2lean once printed for such a value.
//
//lean:trusted
func (w W) String() string { return "?" }

// F gives a W.
func F(n int) any { return W{D: inner.MkW(n)} }

// Is takes any: the test gives it no W.
func Is(x any) bool {
	_, ok := x.(int)
	return ok
}
