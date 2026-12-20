// Package nanreject observes the bits of a NaN where the model cannot (issue
// #337): a function literal, an init function, a package-level variable and
// a function value are GoM terms, and a contract is a pure expression.
package nanreject

import "math"

var Bits = math.Float64bits(math.NaN())

var table []uint64

func init() {
	table = append(table, math.Float64bits(math.NaN()))
}

// Table reads the variables.
//
//lean:ensures true
func Table() (uint64, int) {
	return Bits, len(table)
}

// Lit observes in a function literal.
//
//lean:ensures true
func Lit(x float64) uint64 {
	f := func() uint64 { return math.Float64bits(x) }
	return f()
}

// Value takes the function as a value.
//
//lean:ensures true
func Value(x float64) bool {
	f := math.Signbit
	return f(x)
}

// Contract observes in a contract.
//
//lean:ensures math.Float64bits(x) == result
func Contract(x float64) uint64 {
	return 0
}
