// Package once has two places with one text, where the function in the index
// changes only a variable of another package (issue #1025).
package once

import "example.com/pkgstatedep/lib"

// Append reads one element and writes another.
func Append() int {
	s := make([][]int, 9)
	s[lib.Inc()] = append(s[lib.Inc()], 7)
	return len(s[7])
}
