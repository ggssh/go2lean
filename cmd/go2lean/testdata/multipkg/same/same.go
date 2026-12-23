// Package same uses two packages of one name, and one with the name of a
// function of Go, in its parameters and results. Its test file declares the
// name of the first two, and this file does not (it renames them).
package same

import (
	ak "example.com/multipkg/kinda/kind"
	bk "example.com/multipkg/kindb/kind"
	lk "example.com/multipkg/kindc/len"
)

// F makes the one with one field.
func F(n int) ak.S { return ak.S{N: n} }

// G makes the one with two.
func G(n int) bk.S { return bk.S{N: n, M: 2} }

// Conv takes a type of each.
func Conv(a ak.K, b bk.K, s bk.S, l lk.K) (ak.K, bk.K) { return ak.K(b), bk.K(a) + bk.K(s.M) + bk.K(l) }
