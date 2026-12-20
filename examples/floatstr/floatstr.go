// Package floatstr converts between numbers and text. The model leaves
// the parsed values, errors and formatted text opaque. The differential
// test checks the error paths and the round trip on Go's results.
package floatstr

import (
	"errors"
	"strconv"
)

// Parse gives the float that s has, and whether s is a number.
//
//diff:holds (r1 || r0 == 0) && (s != "" || !r1)
//lean:ensures true
func Parse(s string) (float64, bool) {
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		return 0, false
	}
	return v, true
}

// ParseOr gives the float that s has, or def.
//
//diff:holds s != "" || math.Float32bits(r0) == math.Float32bits(def)
//lean:ensures true
func ParseOr(s string, def float32) float32 {
	v, err := strconv.ParseFloat(s, 32)
	if err != nil {
		return def
	}
	return float32(v)
}

// ErrNotNumber is the error of Check.
var ErrNotNumber = errors.New("not a number")

// Check gives ErrNotNumber if s is not a float.
//
//diff:holds (r0 == nil || errors.Is(r0, ErrNotNumber)) && (s != "" || r0 == ErrNotNumber)
//lean:ensures result == nil || errors.Is(result, ErrNotNumber)
func Check(s string) error {
	if _, err := strconv.ParseFloat(s, 64); err != nil {
		return ErrNotNumber
	}
	return nil
}

// Format gives a decimal representation that parses back to x.
//
//diff:holds roundTrips(x, r0)
//lean:ensures true
func Format(x float64) string {
	return strconv.FormatFloat(x, 'g', -1, 64)
}
