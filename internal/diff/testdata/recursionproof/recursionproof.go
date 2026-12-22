// Package recursionproof has recursive functions whose //lean:decreases
// measure is right (Good, GoodA, GoodB, GoodNames), and wrong: the default proof of a
// wrong one must fail (issue #797).
package recursionproof

//lean:requires n >= 0
//lean:ensures  result == 7
//lean:decreases n
func Good(n int) int {
	if n == 0 {
		return 7
	}
	return Good(n - 1)
}

//lean:ensures  result == 7
//lean:decreases 2 * n
func GoodA(n uint8) int {
	if n == 0 {
		return 7
	}
	return GoodB(n - 1)
}

//lean:ensures  result == 7
//lean:decreases 2*n + 1
func GoodB(n uint8) int { return GoodA(n) }

// GoodNames has parameters with the names that the proof uses.
//
//lean:requires bound >= 0
//lean:ensures  result == ih
//lean:decreases bound
func GoodNames(bound, ih, below, rec_lt int) int {
	if bound == 0 {
		return ih
	}
	rec_lt = bound - 1
	return GoodNames(rec_lt, ih, bound, below)
}

// BadSame never returns.
//
//lean:ensures  result == 7
//lean:decreases n
func BadSame(n int) int { return BadSame(n) }

// BadBelow does not return below 0.
//
//lean:ensures  result == 7
//lean:decreases n
func BadBelow(n int) int {
	if n == 0 {
		return 7
	}
	return BadBelow(n - 1)
}

// BadUp returns, but not because n gets smaller.
//
//lean:ensures  result == 7
//lean:decreases n
func BadUp(n int) int {
	if n >= 5 {
		return 7
	}
	return BadUp(n + 1)
}

// BadA and BadB never return: one of the two calls does not decrease.
//
//lean:ensures  result == 7
//lean:decreases n
func BadA(n uint8) int { return BadB(n) }

//lean:ensures  result == 7
//lean:decreases n
func BadB(n uint8) int { return BadA(n) }

// BadLiteral compares with the measure of the call, in a function literal.
//
//lean:ensures  result == 7
//lean:decreases n
func BadLiteral(n uint8) int {
	f := func(k uint8) int { return BadLiteral(k) }
	return f(n)
}
