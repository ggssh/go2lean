// Package nanbits distinguishes lost NaN payloads from comparable bit patterns.
package nanbits

import "math"

//lean:ensures true
func Payload64() uint64 {
	return math.Float64bits(math.Float64frombits(0xfff8000000000001))
}

//lean:ensures true
func Payload32() uint32 {
	return math.Float32bits(math.Float32frombits(0x7fc00001))
}

//lean:ensures true
func Ordinary() (uint64, uint32) {
	return math.Float64bits(math.Float64frombits(0x8000000000000000)), math.Float32bits(1.5)
}
