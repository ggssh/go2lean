// Package targetorderheap has calls that write the heap in the target of an
// assignment (issue #1029).
package targetorderheap

//lean:heap
type P struct {
	n    int
	next *P
	xs   [4]int
	m    map[int]int
}

//lean:may_panic
func inc(p *P) int { p.n++; return p.n }

//lean:may_panic
func adv(p *P) *P {
	p.n++
	if p.n > 1 {
		return p.next
	}
	return p
}

//lean:may_panic
func mk() *P { q := &P{n: 10}; p := &P{next: q}; return p }

//lean:may_panic
func Idx() (int, int, int) { p := mk(); p.xs[inc(p)] = inc(p); return p.xs[1], p.xs[2], p.n }

//lean:may_panic
func IdxOp() (int, int, int) { p := mk(); p.xs[inc(p)] += 5; return p.xs[1], p.xs[2], p.n }

//lean:may_panic
func IdxInc() (int, int, int) { p := mk(); p.xs[inc(p)]++; return p.xs[1], p.xs[2], p.n }

//lean:may_panic
func PtrOp() (int, int) { p := mk(); adv(p).xs[0] += 7; return p.xs[0], p.next.xs[0] }

//lean:may_panic
func Local() (int, int, int) {
	p := mk()
	a := make([]int, 5)
	a[inc(p)] = inc(p)
	return a[1], a[2], p.n
}

//lean:may_panic
func LocalOp() (int, int, int) {
	p := mk()
	a := make([]int, 5)
	a[inc(p)] += inc(p)
	return a[1], a[2], p.n
}

//lean:may_panic
func Two() (int, int, int) {
	p := mk()
	a := make([]int, 5)
	a[inc(p)], a[inc(p)] = inc(p), inc(p)
	return a[1], a[2], p.n
}

//lean:may_panic
func MapP() (int, int, int) {
	p := mk()
	p.m = map[int]int{}
	p.m[inc(p)] = inc(p)
	return p.m[1], p.m[2], p.n
}

//lean:may_panic
func Mem() (int, int) { p := mk(); x := []int{1, 2, 3}; i := p.n; x[i] = inc(p); return x[0], x[1] }
