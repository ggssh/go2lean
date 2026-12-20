// Package arrays338 is the reproducer of issue #388: make([][2]byte, 1) gave
// an inner slice with no elements in the model, and a proof that the false
// contract of Zero holds was accepted.
package arrays338

// Zero is false by contract: Go returns true.
//
//lean:ensures !result
func Zero() bool {
	b := make([][2]byte, 1)
	return len(b[0][:]) == 2
}

// Right is the true contract of the same function.
//
//lean:ensures result
func Right() bool {
	b := make([][2]byte, 1)
	return len(b[0][:]) == 2
}
