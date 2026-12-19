// Package usesstrict calls a function that a package with no contracts
// leaves out of its model.
package usesstrict

import "example.com/multipkg/strict"

// One is 1.
//
//lean:ensures result == 1
func One() int { _ = strict.Never(); return 1 }
