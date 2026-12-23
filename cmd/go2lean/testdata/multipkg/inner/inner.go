// Package inner has a struct with a field of a struct of an internal
// package, which the packages that import inner cannot name.
package inner

import "example.com/multipkg/inner/internal/x"

// W has a struct of another package.
type W struct{ G x.S }

// MkW makes a W.
func MkW(n int) W { return W{G: x.S{N: n}} }
