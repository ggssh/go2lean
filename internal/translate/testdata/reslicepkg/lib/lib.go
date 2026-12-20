package lib

// Take is fine without //lean:may_panic, but a //lean:may_panic function of
// another package that calls it can prove a false postcondition (issue #407).
//
//lean:requires 0 <= n && n <= len(s)
//lean:ensures result == n
func Take(s []int, n int) int {
	t := s[:n]
	return len(t)
}

// Wrap reaches Take.
func Wrap(s []int, n int) int { return Take(s, n) }

// Whole slices up to len(s) only.
func Whole(s []int) int { return len(s[:len(s)]) }
