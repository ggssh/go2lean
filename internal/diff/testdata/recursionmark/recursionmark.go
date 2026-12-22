// Package recursionmark has panics and strings with the text that run-diff
// uses for a recursive call whose measure does not get smaller (issue #797),
// and functions with the names of the harness.
package recursionmark

func Prefix(n int) int { panic("go2lean: bad input") }

func Exact(n int) int { panic("go2lean: F.notDecreasing") }

func Mark(n int) int { panic("go2lean:\x01 F.notDecreasing") }

func Text(n int) string { return "panic go2lean: F.notDecreasing" }

func MarkText(n int) string { return "panic go2lean:\x01 F.notDecreasing" }

// Differs has a slice past its length: the model stops and Go returns (#400).
func Differs(n int) int {
	x := make([]int, 1, 9)
	x = x[:4]
	return len(x)
}

// MarkReturns panics with the mark for one n that is not an input.
func MarkReturns(n int) int {
	if n == 123456789 {
		panic("go2lean:\x01 F.notDecreasing")
	}
	return n
}

func diffResult(n int) int { return n + 1 }

func diffCall0(n int) int { return n + 2 }

func diffPart0(n int) int { return diffResult(n) + diffCall0(n) }
