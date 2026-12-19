// Package usesstrict calls a package that does not translate.
package usesstrict

import "example.com/multipkg/strict"

// One is 1.
//
//lean:ensures result == 1
func One() int { return strict.Zero() + 1 }
