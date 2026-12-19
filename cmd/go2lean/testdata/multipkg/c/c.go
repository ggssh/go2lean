// Package c calls a function of package a.
package c

import "example.com/multipkg/a"

// Inc2 adds two to x.
//
//lean:requires x < 100
//lean:ensures  result == x + 2
func Inc2(x int) int { return a.Inc(a.Inc(x)) }
