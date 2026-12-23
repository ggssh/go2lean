// Package regs has a function that run-diff skips (a function parameter),
// whose result is a struct with a field of a package that this one does not
// import, and a struct of its own with that field: run-diff of the others
// works.
package regs

import "example.com/multipkg/inner"

// Own holds the struct.
type Own struct{ W inner.W }

// F is skipped.
func F(a int, f func(int) int) Own { return Own{W: inner.MkW(a)} }

// Next is not.
func Next(n int) int { return n + 1 }
