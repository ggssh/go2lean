package redeclcopyreject

type S struct {
	b []int
	n int
}
type G struct{ s S }

var g = S{b: []int{1, 2}}

func mk(n int) (S, bool)     { return S{b: []int{n, n + 1}, n: n}, n > 0 }
func same(s S) (S, bool)     { return s, true }
func head(b []int) (S, bool) { return S{b: b}, true }

// Writes through a variable that := redeclared as a copy: Go's original sees
// the write, so each function is rejected (issue #764).
func D1(q S) (int, int) { // copy of param by redeclare
	s, _ := mk(1)
	s, z := q, 3
	s.b[0] = 9
	return q.b[0], z
}
func D2(n int) (int, int) { // copy of a live local
	a, _ := mk(n)
	s, _ := mk(1)
	s, z := a, 3
	s.b[0] = 9
	return a.b[0], z
}
func D3(n int) (int, bool) { // through a call
	a, _ := mk(n)
	s, _ := mk(1)
	s, ok := same(a)
	s.b[0] = 9
	return a.b[0], ok
}
func D8(n int) (int, int) { // copy made by the redeclare's RHS
	s, _ := mk(n)
	c, _ := mk(1)
	c, z := s, 1
	s.b[0] = 9
	return c.b[0], z
}
func D12(b []int) (int, bool) {
	s, _ := mk(1)
	s, ok := head(b)
	s.b[0] = 9
	return b[0], ok
}
