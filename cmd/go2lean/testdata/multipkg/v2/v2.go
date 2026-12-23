// Package v2 imports a package whose name is not that of its directory.
package v2

import "example.com/multipkg/ex/v2"

// F takes and gives the types of ex.
func F(a ex.S, k ex.K) ex.S { a.N += int(k); return a }

// Zero writes an element of a parameter, which the test prints.
func Zero(ts []ex.T) {
	if len(ts) > 0 {
		ts[0].N = 0
	}
}
