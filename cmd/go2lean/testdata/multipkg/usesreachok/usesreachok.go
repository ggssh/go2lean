// Package usesreachok calls a function of a package with no contracts, and
// the Lean model of both builds.
package usesreachok

import "example.com/multipkg/reach"

// F doubles, and its result is not known to the proof (a call of another
// package is opaque).
//
//lean:requires x >= 0 && x < 1000
//lean:ensures true
func F(x int) int { return reach.Double(x) }
