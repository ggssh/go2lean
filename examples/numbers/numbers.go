// Package numbers has integer functions with loops, for go2lean issue #2.
package numbers

// Gcd returns the greatest common divisor of a and b (Euclid's algorithm).
//
//lean:requires a >= 0 && b >= 0
//lean:ensures  result >= 0
//lean:ensures  (result == 0) == (a == 0 && b == 0)
func Gcd(a, b int) int {
	x, y := a, b
	//lean:invariant x >= 0 && y >= 0
	//lean:invariant (x == 0 && y == 0) == (a == 0 && b == 0)
	//lean:decreases y
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

// IsPrime reports whether n is a prime number.
//
// The loop condition is i <= n/i, not i*i <= n: for n near MaxInt64,
// i*i overflows and the loop does not stop where it must.
//
// The contract says what trial division finds: a prime has no divisor d
// from 2 with d <= n/d, and a number from 2 that is not a prime has one.
//
//lean:ensures result ==> n >= 2
//lean:ensures result ==> forall d int :: 2 <= d && d <= n/d ==> n%d != 0
//lean:ensures !result && n >= 2 ==> exists d int :: 2 <= d && d <= n/d && n%d == 0
func IsPrime(n int) bool {
	if n < 2 {
		return false
	}
	//lean:invariant 2 <= i && i <= n
	//lean:invariant forall d int :: 2 <= d && d < i ==> n%d != 0
	//lean:decreases n - i
	for i := 2; i <= n/i; i++ {
		if n%i == 0 {
			return false
		}
	}
	return true
}

// Isqrt returns the integer square root of n: the largest r where r*r <= n.
//
//lean:requires n >= 0
//lean:ensures  result >= 0 && result*result <= n && n < (result+1)*(result+1)
func Isqrt(n int) int {
	r := 0
	//lean:invariant 0 <= r && r*r <= n
	//lean:decreases n - r
	for r+1 <= n/(r+1) {
		r++
	}
	return r
}
