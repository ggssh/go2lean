// Package usesreach calls a function of a package with no contracts, which
// also has a function with no model that nothing here uses.
package usesreach

import "example.com/multipkg/reach"

// F is 2x.
//
//lean:requires x >= 0 && x < 1000
//lean:ensures result == 2*x
func F(x int) int { return reach.Double(x) }
