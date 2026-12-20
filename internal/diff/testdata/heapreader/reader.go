// Package heapreader tests a fallible read in a package with shared state.
package heapreader

import "io"

var count int

func Set(r int) { count = r }

// If the reader returns, the new count is bounded by the buffer size.
//
//lean:may_panic
//lean:ensures 0 <= result && result <= 4
//lean:ensures count == result
func ReadCount(source io.Reader) int {
	var buf [4]byte
	n, _ := io.ReadFull(source, buf[:])
	count = n
	return count
}
