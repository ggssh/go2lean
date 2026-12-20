// Package nanobserve observes the bits and the sign of NaNs (issue #337).
// Lean has one NaN, so each observation is an input that runs in GoIO and
// has a new tick: a proof cannot equate two observations of NaNs that Go
// keeps apart by payload or sign.
package nanobserve

import "math"

// SameBits compares the bits of two floats.
//
//lean:ensures true
func SameBits(a, b float64) bool {
	return math.Float64bits(a) == math.Float64bits(b)
}

// SameBits32 compares the bits of two float32.
//
//lean:ensures true
func SameBits32(a, b float32) bool {
	return math.Float32bits(a) == math.Float32bits(b)
}

// SameSign compares the signs of two floats.
//
//lean:ensures true
func SameSign(a, b float64) bool {
	return math.Signbit(a) == math.Signbit(b)
}

// WithSign gives x with the sign of s, twice.
//
//lean:ensures true
func WithSign(x, s float64) (float64, float64) {
	return math.Copysign(x, s), math.Copysign(x, s)
}

// Caller reads an input through a call of the program.
//
//lean:ensures true
func Caller(a, b float64) bool {
	return SameBits(a, b)
}
