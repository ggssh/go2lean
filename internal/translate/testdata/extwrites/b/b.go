// Package b is the reproducer of issue #721: the init function of package
// w sets a.Limit to 20, so F gives 20, and the contract must not prove.
package b

import (
	"example.com/extwrites/a"
	_ "example.com/extwrites/w"
)

// F gives the limit of a.
//
//lean:ensures result == 10
func F() int { return a.Get() }
