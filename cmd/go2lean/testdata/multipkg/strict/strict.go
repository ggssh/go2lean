// Package strict has no contracts, and a function that does not translate.
// Its model leaves that function out; a use of it in another package is an
// error.
package strict

// Zero is 0.
func Zero() int { return 0 }

// Never gives a channel.
func Never() chan int { return nil }
