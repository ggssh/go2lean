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

// Scale gives x times 10^n, with the 10^n of math.Pow10, and its rounding to an integer with
// ties to even.
//
//lean:ensures true
func Scale(x float64, n int) (float64, float64) {
	y := x * math.Pow10(n)
	return y, math.RoundToEven(y)
}

// Step32 gives the next float32 after x towards y.
//
//lean:ensures true
func Step32(x, y float32) float32 {
	return math.Nextafter32(x, y)
}

// Special gives the values of the special functions of math at x, which the model does not
// know: the inverse hyperbolic functions, Sincos, Lgamma, Erfinv, Erfcinv and the Bessel
// functions of order 0, 1 and n.
//
//lean:ensures true
func Special(x float64, n int) []float64 {
	s, c := math.Sincos(x)
	lg, sign := math.Lgamma(x)
	return []float64{math.Asinh(x), math.Acosh(x), math.Atanh(x), s, c, lg, float64(sign),
		math.Erfinv(x), math.Erfcinv(x), math.J0(x), math.J1(x), math.Jn(n, x),
		math.Y0(x), math.Y1(x), math.Yn(n, x)}
}
