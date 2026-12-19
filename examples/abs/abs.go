// Package abs is the first go2lean example.
//
// The Lean model is lean/Examples/Gen/Abs.lean, and the proof is
// lean/Examples/Proofs/Abs.lean.
package abs

// Abs returns the absolute value of x.
//
// Without the requires line the proof fails: -MinInt64 overflows to
// MinInt64, which is negative. (A contract can name constants only from
// packages that the file imports, so this one is written as -1 << 63.)
//
//lean:requires x != -1 << 63
//lean:ensures  result >= 0
//lean:ensures  result == x || result == -x
func Abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
