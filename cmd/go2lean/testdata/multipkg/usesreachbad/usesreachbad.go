// Package usesreachbad calls a function that a package with no contracts
// leaves out of its model: an error with the reason.
package usesreachbad

import "example.com/multipkg/reach"

// G calls Bad.
//
//lean:ensures true
func G() bool { return reach.Bad() == nil }
