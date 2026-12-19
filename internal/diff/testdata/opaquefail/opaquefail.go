// Package opaquefail has a //diff:holds property that Go's result does not
// satisfy: run-diff must report it, whether the model is known or not.
package opaquefail

import "math"

// Root is the square root of x.
//
//diff:holds r0 >= 0
//lean:ensures true
func Root(x float64) float64 { return math.Sqrt(x) + math.Pow(x, 1) - x }
