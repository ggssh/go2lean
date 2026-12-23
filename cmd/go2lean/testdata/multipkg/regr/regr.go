// Package regr has a function whose result the test cannot print, a struct
// with a field of a package that this one does not import: refute of another
// function works.
package regr

import "example.com/multipkg/inner"

// F gives the struct.
//
//lean:ensures true
func F(a int) inner.W { return inner.MkW(a) }

// Next has nothing to do with it.
//
//lean:requires n < 100
//lean:ensures result != 5
func Next(n int) int { return n + 1 }
