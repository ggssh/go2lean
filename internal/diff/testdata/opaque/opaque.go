// Package opaque has functions whose models reach opaque values
// (math.Pow, strconv.ParseFloat), for the tests of run-diff on results that
// the model does not know (issues #149, #189, #326), and one that reaches
// none (Plain).
package opaque

import (
	"math"
	"strconv"
	"strings"
)

// Power is x to the power y. The model does not know the value.
//
//diff:holds r0 == r0 || r0 != r0
//diff:holds y != 0 || r0 == 1
//lean:ensures true
func Power(x, y float64) float64 { return math.Pow(x, y) }

// Parse reads a float. The model does not know the value, or the error.
//
//diff:holds len(s) > 0 || !r1
//lean:ensures true
func Parse(s string) (float64, bool) {
	v, err := strconv.ParseFloat(s, 64)
	if err != nil {
		return 0, false
	}
	return v, true
}

// Twice calls Power: the models that it reaches are those of Power.
//
//lean:ensures true
func Twice(x float64) float64 { return Power(x, 2) + Power(x, 2) }

// Plain reaches no opaque value, and is compared with Go.
//
//lean:ensures result >= 0
func Plain(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

// Has reaches an exact model (strings.Contains): its calls are compared.
//
//lean:ensures true
func Has(s, t string) bool { return strings.Contains(s, t) }
