// Package nanbits distinguishes lost NaN payloads from comparable bit patterns.
package nanbits

import "math"

// Same sign, different payloads. A model that reuses an observation would
// prove equality here because Lean canonicalizes both NaNs.
//
//lean:ensures true
func Payload64() bool {
	a := math.Float64frombits(0x7ff8000000000001)
	b := math.Float64frombits(0x7ff8000000000002)
	return math.Float64bits(a) == math.Float64bits(b)
}

// The quiet and signaling NaNs of #337.
//
//lean:ensures true
func Payload32() bool {
	a := math.Float32frombits(0x7fc00001)
	b := math.Float32frombits(0x7f800001)
	return math.Float32bits(a) == math.Float32bits(b)
}

//lean:ensures true
func SameSign() bool {
	n := math.Float64frombits(0x7ff8000000000001)
	return math.Signbit(n) == math.Signbit(-n)
}

//lean:ensures true
func SameCopy() bool {
	n := math.Float64frombits(0x7ff8000000000001)
	return math.Copysign(1, n) == math.Copysign(1, -n)
}

// Even if the compiled stand-in agrees by chance, a computed NaN is opaque.
//
//lean:ensures true
func Computed() uint64 {
	z := 0.0
	return math.Float64bits(z / z)
}

//lean:ensures true
func Ordinary() (uint64, uint32, bool, float64, float64) {
	nz := math.Float64frombits(0x8000000000000000)
	return math.Float64bits(nz), math.Float32bits(1.5), math.Signbit(nz),
		math.Copysign(1, nz), math.Copysign(nz, 1)
}
