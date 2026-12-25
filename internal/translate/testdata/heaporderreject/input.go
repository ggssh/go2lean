// Package heaporderreject reads a field of a node and calls a function that writes
// the field, in one statement: Go does not say which is first (issue #1031).
package heaporderreject

type V struct{ v int }

//lean:heap
type P struct {
	n, k int
	next *P
	xs   []int
	in   V
}

func inc(p *P) int { p.n++; return p.n }

func up(p *P) int { return inc(p) + 1 }

func reset(p *P) int { *p = P{}; return 1 }

func grow(p *P) int { p.xs = []int{1, 2}; return 0 }

func inner(p *P) int { p.in.v++; return p.in.v }

func swap(p *P) int { p.next = nil; return 1 }

func add(a, b int) int { return a + b }

func Sum(p *P) int { return p.n + inc(p) }

func After(p *P) int { return inc(p) + p.n }

func Op(p *P) { p.n += inc(p) }

func Args(p *P) int { return add(p.n, inc(p)) }

func Through(p *P) int { return p.n + up(p) }

func Other(p, q *P) int { return q.n + inc(p) }

func Star(p *P) int { return p.k + reset(p) }

func Index(p *P) { p.xs[0] = grow(p) }

func Value(p *P) int { x := p.xs[inc(p)] + grow(p); return x }

func In(p *P) int { return p.in.v + inner(p) }

func Next(p *P) int { return p.next.k + swap(p) }

func Cond(p *P) int {
	if p.n == inc(p) {
		return 1
	}
	return 0
}

func Tuple(p *P) (int, int) {
	a, b := p.n, inc(p)
	return a, b
}

func Tag(p *P) int {
	switch p.n + inc(p) {
	case 1:
		return 1
	}
	return 0
}

func Side(p *P, b bool) bool { return b && p.n == inc(p) }

func Local(p *P) int {
	var a, b = inc(p), p.n
	return a - b
}

//lean:heap
type Q struct{ n int }

func bump(q *Q) int { q.n++; return q.n }

func Copy(q *Q) int { x, y := *q, bump(q); return x.n + y }

// set writes through a pointer, and hit gives it the address of a field.
func set(x *int) { *x = 5 }

func hit(p *P) int { set(&p.n); return 1 }

func SumHit(p *P) int { return p.n + hit(p) }

func OpHit(p *P) { p.n += hit(p) }

func (v *V) hit() int { v.v += 5; return 1 }

func hitIn(p *P) int { return p.in.hit() }

func SumIn(p *P) int { return p.in.v + hitIn(p) }

type R struct{ b V }

func (r *R) hit() int { return r.b.hit() }

//lean:heap
type N struct{ r R }

func hitNested(n *N) int { return n.r.hit() }

func SumNested(n *N) int { return n.r.b.v + hitNested(n) }

type W[T any] struct{ v T }

func (w W[T]) up(p *P) int { p.n++; return p.n }

func Generic(p *P) int { w := W[int]{}; return p.n + w.up(p) }

//lean:heap
type node struct {
	v    int
	next *node
	s    []int
}

func (n *node) adv() *node { n.v += 10; return n.next }

func (n *node) me() *node { n.v++; return n }

func CallInTarget(n *node) { n.adv().v = 7 - n.next.v }

func CallBeforeIndex(n *node) { n.me().s[n.v]++ }

func IndexOfTarget(p *P, x []int) { x[p.n] = inc(p) }
