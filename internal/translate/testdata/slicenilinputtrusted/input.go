// Package slicenilinputtrusted compares the result of a trusted function with nil:
// the model does not have the body, so the comparison is an input.
package slicenilinputtrusted

//lean:trusted
func trusted() []int { return []int{} }

//lean:ensures true
func Trusted() bool { return trusted() == nil }
