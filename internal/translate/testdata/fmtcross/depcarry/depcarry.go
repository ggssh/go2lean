// Package depcarry has an error type with memory in it, for trustcarry.
package depcarry

// Failed is an error with memory in it.
type Failed []int

func (Failed) Error() string { return "" }

//lean:trusted
func Wrap(s []int) Failed { return Failed(s) }
