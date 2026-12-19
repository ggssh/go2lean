// Package features uses each Go construct that go2lean translates in M1, so
// that CI checks that the Lean output compiles and that the contracts hold.
package features

// Point is a struct value.
type Point struct {
	X, Y int
}

// Rect has a struct field.
type Rect struct {
	Min, Max Point
	Filled   bool
}

// Clamp has a switch without a tag and a multiple result.
//
//lean:requires lo <= hi
//lean:ensures  lo <= v && v <= hi
//lean:ensures  changed == (x < lo || x > hi)
func Clamp(x, lo, hi int) (v int, changed bool) {
	switch {
	case x < lo:
		return lo, true
	case x > hi:
		return hi, true
	}
	return x, false
}

// Sign has a switch with a tag and a default.
//
//lean:ensures result == -1 || result == 0 || result == 1
//lean:ensures (result == 1) == (x > 0)
//lean:ensures (result == 0) == (x == 0)
func Sign(x int64) int64 {
	switch c := x > 0; c {
	case true:
		return 1
	default:
		if x == 0 {
			return 0
		}
		return -1
	}
}

// Move changes a struct field and returns a new struct.
//
//lean:requires p.X < 1000 && p.X > -1000
//lean:ensures  result.X == p.X + 1 && result.Y == p.Y
func Move(p Point) Point {
	p.X++
	return p
}

// Widen changes a nested field.
//
//lean:requires r.Max.X < 1000
//lean:ensures  result.Max.X == r.Max.X + 1 && result.Min == r.Min && result.Filled == r.Filled
func Widen(r Rect) Rect {
	r.Max.X += 1
	return r
}

// Swap has a parallel assignment.
//
//lean:ensures result0 == b && result1 == a
func Swap(a, b int) (int, int) {
	a, b = b, a
	return a, b
}

// Shadow declares x again in an inner block.
//
//lean:ensures result == x
func Shadow(x int) int {
	y := x
	{
		x := 7
		y = y + x - 7
	}
	return y
}

// Low8 converts between integer types.
//
//lean:ensures result <= 255
//lean:ensures x >= 0 ==> int(result) == x % 256
func Low8(x int) uint8 {
	return uint8(x)
}

// SafeDiv divides only if d is not zero: the second operand of && must not
// panic when d is zero.
//
//lean:ensures !result || d != 0
//lean:ensures d == 1 ==> result == (n > 0)
func SafeDiv(n, d int) bool {
	return d != 0 && n/d > 0
}

// Bits uses the bit operators and constant shifts.
//
//lean:ensures result >= 0
func Bits(x uint32) uint32 {
	y := (x &^ 0xF0) | (x & 0x0F) ^ 0x3
	return y<<2>>1 + uint32(Sum3(1, 2, 3)&0)
}

// Sum3 calls another function.
//
//lean:requires a <= 1000 && b <= 1000 && c <= 1000
//lean:requires a >= -1000 && b >= -1000 && c >= -1000
//lean:ensures  result == a + b + c
func Sum3(a, b, c int) int {
	return add(add(a, b), c)
}

//lean:requires x <= 1<<40 && y <= 1<<40 && x >= -(1<<40) && y >= -(1<<40)
//lean:ensures  result == x + y
func add(x, y int) int {
	return x + y
}

// CountDown has a loop with break and a named result.
//
//lean:requires n >= 0
//lean:ensures  steps >= 0
//lean:ensures  steps <= old(n) && steps <= 1000
func CountDown(n int) (steps int) {
	//lean:invariant n >= 0 && steps >= 0 && steps <= 1000
	//lean:invariant n + steps == entry(n)
	//lean:decreases n
	for n > 0 {
		if steps == 1000 {
			break
		}
		n--
		steps++
	}
	return
}
