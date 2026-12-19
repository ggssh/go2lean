// Package strict has no contracts, so each construct that go2lean does not
// translate is an error, and the package has no model.
package strict

// Zero is 0.
func Zero() int { return 0 }

// Never gives a channel.
func Never() chan int { return nil }
