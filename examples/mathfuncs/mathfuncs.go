// Package mathfuncs has the functions of package math whose values the model does
// not know (go2lean issue #60): Pow, Exp, Log, Log2, Log10, Sin, Cos, Cbrt, Hypot,
// Tan, Asin, Acos, Atan, Atan2, Sinh, Cosh, Tanh, Exp2, Expm1, Log1p, Erf, Erfc and
// Gamma.
// Go computes them in its own code, and the result can differ from the C library in
// the last bit, so a proof knows no value and the differential test does not run
// this package.
package mathfuncs

import "math"

// Compound gives principal * (1 + rate)^years.
//
//lean:ensures true
func Compound(principal, rate float64, years int) float64 {
	return principal * math.Pow(1+rate, float64(years))
}

// Decibels gives the level of a power ratio in decibels, or 0 if the ratio is not positive.
//
//lean:ensures true
func Decibels(ratio float64) float64 {
	if !(ratio > 0) {
		return 0
	}
	return 10 * math.Log10(ratio)
}

// Bits gives the number of bits that n needs, or 0 if n is not positive.
//
//lean:ensures true
func Bits(n int) int {
	if n <= 0 {
		return 0
	}
	return int(math.Floor(math.Log2(float64(n)))) + 1
}

// Growth gives e^x - 1 for a value x of a number of years, and its natural logarithm.
//
//lean:ensures true
func Growth(x float64) (float64, float64) {
	return math.Exp(x) - 1, math.Log(1 + x)
}

// UnitPoint gives the coordinates on the unit circle at angle x in radians.
//
//lean:ensures true
func UnitPoint(x float64) (float64, float64) {
	return math.Cos(x), math.Sin(x)
}

// CubeRoot gives the cube root of x.
//
//lean:ensures true
func CubeRoot(x float64) float64 {
	return math.Cbrt(x)
}

// Distance gives the distance from the origin to (x, y).
//
//lean:ensures true
func Distance(x, y float64) float64 {
	return math.Hypot(x, y)
}

// Polar gives the angle of (x, y) in radians, and the angle back as a slope.
//
//lean:ensures true
func Polar(x, y float64) (float64, float64) {
	a := math.Atan2(y, x)
	return a, math.Tan(a)
}

// Angles gives the arc sine, arc cosine and arc tangent of x.
//
//lean:ensures true
func Angles(x float64) (float64, float64, float64) {
	return math.Asin(x), math.Acos(x), math.Atan(x)
}

// Hyperbolic gives the hyperbolic sine, cosine and tangent of x.
//
//lean:ensures true
func Hyperbolic(x float64) (float64, float64, float64) {
	return math.Sinh(x), math.Cosh(x), math.Tanh(x)
}

// Interest gives 2^x, e^x - 1 and log(1 + x).
//
//lean:ensures true
func Interest(x float64) (float64, float64, float64) {
	return math.Exp2(x), math.Expm1(x), math.Log1p(x)
}

// Normal gives the error function of x, its complement, and the gamma function of x.
//
//lean:ensures true
func Normal(x float64) (float64, float64, float64) {
	return math.Erf(x), math.Erfc(x), math.Gamma(x)
}
