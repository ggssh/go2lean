// Package floats has float64 and float32, for go2lean issue #60. A float is
// opaque in the proofs: a proof shows that a function does not panic and
// that its results that are not floats have the stated values, and it
// knows no value or order of a float. The differential test compares the
// float results with Go bit for bit.
package floats

import (
	"math"
	"strconv"
)

// Celsius is a temperature.
type Celsius float64

// Fahrenheit gives the temperature in degrees Fahrenheit.
//
//lean:ensures true
func (c Celsius) Fahrenheit() float64 {
	return float64(c)*9/5 + 32
}

// Point is a point of the plane.
type Point struct {
	X, Y float64
}

// Dist gives the distance between two points.
//
//lean:ensures true
func Dist(a, b Point) float64 {
	dx := a.X - b.X
	dy := a.Y - b.Y
	return math.Sqrt(dx*dx + dy*dy)
}

// Mean gives the mean of xs, or 0 if xs is empty.
//
//lean:ensures true
func Mean(xs []float64) float64 {
	if len(xs) == 0 {
		return 0
	}
	sum := 0.0
	//lean:invariant true
	for _, x := range xs {
		sum += x
	}
	return sum / float64(len(xs))
}

// Percent gives part as a percentage of total, or 0 if total is 0.
//
//lean:ensures true
func Percent(part, total int) float64 {
	if total == 0 {
		return 0
	}
	return float64(part) * 100 / float64(total)
}

// Classify says what kind of number x is: 0 for NaN, 1 and -1 for the
// infinities, -2 for a negative number, 2 for zero, 3 for a positive number.
//
//lean:ensures -2 <= result && result <= 3
func Classify(x float64) int {
	if math.IsNaN(x) {
		return 0
	}
	if math.IsInf(x, 1) {
		return 1
	}
	if math.IsInf(x, -1) {
		return -1
	}
	if x < 0 {
		return -2
	}
	if x == 0 {
		return 2
	}
	return 3
}

// Round gives x rounded to the nearest integer, and 0 for NaN and the
// infinities. For a value out of the range of int, Go gives a value that
// depends on the machine.
//
//lean:ensures true
func Round(x float64) int {
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return 0
	}
	return int(math.Floor(x + 0.5))
}

// Clamp gives x, or the nearest of lo and hi.
//
//lean:ensures true
func Clamp(x, lo, hi float64) float64 {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// NaNToZero gives 0 for NaN, and x otherwise.
//
//lean:ensures true
func NaNToZero(x float64) float64 {
	if x != x {
		return 0
	}
	return x
}

// Halve gives half of x in single precision.
//
//lean:ensures true
func Halve(x float32) float32 {
	return x / 2
}

// Widen gives x as a float64, and Narrow the reverse.
//
//lean:ensures true
func Widen(x float32) float64 {
	return float64(x)
}

// Narrow gives x as a float32.
//
//lean:ensures true
func Narrow(x float64) float32 {
	return float32(x)
}

// Scale gives x times the integer n, as a float.
//
//lean:ensures true
func Scale(x float64, n uint8) float64 {
	return x * float64(n)
}

// Format gives x with two decimals. The model does not know the text.
//
//lean:ensures true
func Format(x float64) string {
	return strconv.FormatFloat(x, 'f', 2, 64)
}

// Limits gives the largest float64 and the infinities.
//
//lean:ensures true
func Limits(sign int) float64 {
	if sign == 0 {
		return math.MaxFloat64
	}
	return math.Inf(sign)
}

// Total adds the numbers below n, and the first element of xs.
//
//lean:requires n >= 0
//lean:ensures true
func Total(xs []float64, n int) float64 {
	sum := 0.0
	//lean:invariant 0 <= i && i <= n
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		sum += float64(i)
	}
	if len(xs) > 0 {
		sum += xs[0]
	}
	return sum
}

// Trunc gives x without its fraction.
//
//lean:ensures true
func Trunc(x float64) float64 {
	return math.Trunc(x)
}

// RoundHalf gives x rounded to the nearest integer, halves away from zero.
//
//lean:ensures true
func RoundHalf(x float64) float64 {
	return math.Round(x)
}

// Remainder gives the remainder of x / y, with the sign of x.
//
//lean:ensures true
func Remainder(x, y float64) float64 {
	return math.Mod(x, y)
}

// Larger gives the larger of x and y.
//
//lean:ensures true
func Larger(x, y float64) float64 {
	return math.Max(x, y)
}

// Smaller gives the smaller of x and y.
//
//lean:ensures true
func Smaller(x, y float64) float64 {
	return math.Min(x, y)
}

// ClampInt gives n in the range of int32.
//
//lean:ensures result >= -2147483648 && result <= 2147483647
func ClampInt(n int64) int64 {
	if n > math.MaxInt32 {
		return math.MaxInt32
	}
	if n < math.MinInt32 {
		return math.MinInt32
	}
	return n
}

// Big tells if n is the largest int64.
//
//lean:ensures result == (n == 9223372036854775807)
func Big(n int64) bool {
	return n == math.MaxInt64
}

// Bits gives the IEEE 754 bit pattern of x.
//
//lean:ensures true
func Bits(x float64) uint64 {
	return math.Float64bits(x)
}

// FromBits gives the float64 with the IEEE 754 bit pattern b.
//
//lean:ensures true
func FromBits(b uint64) float64 {
	return math.Float64frombits(b)
}

// Bits32 gives the IEEE 754 bit pattern of x.
//
//lean:ensures true
func Bits32(x float32) uint32 {
	return math.Float32bits(x)
}

// FromBits32 gives the float32 with the IEEE 754 bit pattern b.
//
//lean:ensures true
func FromBits32(b uint32) float32 {
	return math.Float32frombits(b)
}

// Negative tells whether the sign bit of x is set, so also for -0 and a NaN with
// the sign bit.
//
//lean:ensures true
func Negative(x float64) bool {
	return math.Signbit(x)
}

// WithSign gives the magnitude of x with the sign of s.
//
//lean:ensures true
func WithSign(x, s float64) float64 {
	return math.Copysign(x, s)
}

// Split gives the fraction in [0.5, 1) and the power of two of x.
//
//lean:ensures true
func Split(x float64) (float64, int) {
	return math.Frexp(x)
}

// TimesPow2 gives x times 2^n.
//
//lean:ensures true
func TimesPow2(x float64, n int) float64 {
	return math.Ldexp(x, n)
}

// Parts gives the integer part and the fraction of x, both with the sign of x.
//
//lean:ensures true
func Parts(x float64) (float64, float64) {
	return math.Modf(x)
}

// Next gives the float after x in the direction of y.
//
//lean:ensures true
func Next(x, y float64) float64 {
	return math.Nextafter(x, y)
}

// Excess gives how far x is above y, and 0 if it is not.
//
//lean:ensures true
func Excess(x, y float64) float64 {
	return math.Dim(x, y)
}

// Exponent gives the binary exponent of x, as a float and as an int.
//
//lean:ensures true
func Exponent(x float64) (float64, int) {
	return math.Logb(x), math.Ilogb(x)
}

// Rem gives the IEEE 754 remainder of x by y: x - n*y, with n the integer nearest to x/y.
//
//lean:ensures true
func Rem(x, y float64) float64 {
	return math.Remainder(x, y)
}

// MulAdd gives x*y + z with one rounding.
//
//lean:ensures true
func MulAdd(x, y, z float64) float64 {
	return math.FMA(x, y, z)
}
