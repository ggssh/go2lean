// Package opaques has functions whose models reach values that the model
// does not know, for the tests of go2lean refute (issues #144 and #145).
package opaques

import (
	"math"
	"time"
)

// Nanos is the duration of s in nanoseconds. time.ParseDuration is opaque in
// the model; its compiled code gives 0, and Go gives the duration.
//
//lean:ensures result != 0
func Nanos(s string) int64 {
	d, _ := time.ParseDuration(s)
	return int64(d)
}

// NanosZero is Nanos with the opposite contract: the compiled code of the
// model meets it, and Go does not.
//
//lean:ensures result == 0
func NanosZero(s string) int64 {
	d, _ := time.ParseDuration(s)
	return int64(d)
}

// F32b converts f to an int32. Out of range, Go gives a value that depends
// on the machine (MinInt32 on amd64), and the model does not know it.
//
//lean:ensures result != -694967296
func F32b(f float64) int32 {
	return int32(f)
}

// Trunc8 converts f to an int8: exact for a value that fits.
//
//lean:ensures result != 3
func Trunc8(f float64) int8 {
	return int8(f)
}

// Digit is trusted: the model has no body for it.
//
//lean:trusted
//lean:ensures result >= 0 && result <= 9
func Digit(s string) int {
	return int(s[0] - '0')
}

// Twice is two times Digit. The compiled model of Digit is a placeholder.
//
//lean:ensures result != 0
func Twice(s string) int {
	return 2 * Digit(s)
}

// Keys counts the keys of m in the order of a range loop. The model does
// not know the order (GoMap.order), so its compiled stand-in decides
// nothing, but the count does not depend on it.
//
//lean:ensures result != 1
func Keys(m map[string]int) int {
	n := 0
	for range m {
		n++
	}
	return n
}

// First is the first key that a range loop gives. Go picks the order at
// random and the model does not know it (GoMap.order): the compiled stand-in
// gives one key, so refute must not decide the contract with it (the
// corpus program maps/range-first-key of OathTech/golean).
//
//lean:ensures result != 1
func First(m map[int]int) int {
	first := -1
	for k := range m {
		if first < 0 {
			first = k
		}
	}
	return first
}

// Short is the length of s, and calls time.ParseDuration only for a long
// s: for a short one the kernel decides without it.
//
//lean:ensures result != 2
func Short(s string) int {
	if len(s) > 5 {
		d, _ := time.ParseDuration(s)
		return int(d)
	}
	return len(s)
}

// SameBits says that a and b have the same bits. Lean has one NaN, and Go
// keeps the sign and the payload: each observation is an input with a new
// tick (issue #337), so the model does not know whether two NaNs agree.
//
//lean:ensures result
func SameBits(a, b float64) bool {
	return math.Float64bits(a) == math.Float64bits(b)
}

// NaNBits says that the NaN and the NaN with the sign of x have the same
// bits: false in Go for a negative x.
//
//lean:ensures result
func NaNBits(x float64) bool {
	return SameBits(math.NaN(), math.Copysign(math.NaN(), x))
}

// SameSign says that a and b have the same sign.
//
//lean:ensures result
func SameSign(a, b float64) bool {
	return math.Signbit(a) == math.Signbit(b)
}

// NaNSign says that the NaN and the NaN with the sign of x have the same sign.
//
//lean:ensures result
func NaNSign(x float64) bool {
	return SameSign(math.NaN(), math.Copysign(math.NaN(), x))
}

// Negated says that the sign of x, copied onto NaN, is the sign of x.
//
//lean:ensures result
func Negated(x float64) bool {
	return math.Signbit(math.Copysign(math.NaN(), x)) == math.Signbit(x)
}
