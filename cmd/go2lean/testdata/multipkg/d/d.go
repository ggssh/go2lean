// Package d has a contract that is false, for go2lean refute.
package d

import "example.com/multipkg/a"

// Next adds one to x. Its contract is false for x >= 99.
//
//lean:requires x < 999
//lean:ensures  result < 100
func Next(x int) int { return a.Inc(x) }
