package reslicemaypanic

// Issue #400: Go allows s[:n] up to cap(s), and the model has no capacity, so
// with //lean:may_panic a contract could prove a false postcondition about
// Reslice (it returns 3 in Go). The translator rejects it.

//lean:may_panic
//lean:ensures result == 99
func Reslice() int {
	s := make([]int, 1, 4)
	t := s[:3]
	return len(t)
}

// Three indexes: the bound is max.
//
//lean:may_panic
func Reslice3(s []int, n int) int {
	t := s[0:0:n]
	return len(t)
}

// Not rejected: the bound is len(s), a constant 0, absent, a string or an array.

//lean:may_panic
func Fine(s []int, str string, a [4]int) int {
	t := s[1:len(s)]
	u := s[:0]
	v := s[1:]
	w := str[:2]
	x := a[:3]
	y := s[0:len(s):len(s)]
	return len(t) + len(u) + len(v) + len(w) + len(x) + len(y)
}

// Not rejected: no //lean:may_panic, so the proof shows that the model does
// not panic, and then Go does not.
//
//lean:requires n <= len(s)
//lean:ensures result == n
func NoPanic(s []int, n int) int {
	t := s[:n]
	return len(t)
}
