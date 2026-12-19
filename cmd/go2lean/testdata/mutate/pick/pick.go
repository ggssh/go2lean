// Package pick is the test of go2lean mutate: one function with two
// contracts, one that says all and one that says too little.
package pick

// Max returns the larger of a and b. The contract says all of it.
//
//lean:ensures result >= a && result >= b
//lean:ensures result == a || result == b
func Max(a, b int64) int64 {
	if a > b {
		return a
	}
	return b
}

// MaxWeak is Max with a contract that the smaller of a and b meets too.
//
//lean:ensures result == a || result == b
func MaxWeak(a, b int64) int64 {
	if a > b {
		return a
	}
	return b
}

// Half is not tested: its contract says little on purpose.
//
//lean:weak only the absence of a panic matters
func Half(a int64) int64 {
	return a / 2
}
