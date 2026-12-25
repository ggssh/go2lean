// Package heaporder has a call that writes a node in a statement with a read of the
// heap, where the order is fixed or does not count (issue #1031).
package heaporder

type V struct{ v int }

//lean:heap
type P struct {
	n, k int
	next *P
	in   V
}

//lean:requires p != nil && 0 <= p.n && p.n < 100
//lean:ensures p.n == old(p.n) + 1 && result == p.n
func inc(p *P) int { p.n++; return p.n }

func plus(p *P, x int) int { p.n += x; return p.n }

// Another field.
func Field(p *P) int { return p.k + inc(p) }

// The argument of the call is before it.
func Arg(p *P) int { return plus(p, p.n) }

// The left side of && is before the right side.
func And(p *P) bool { return p.n > 0 && inc(p) > 2 }

func Or(p *P) bool { return inc(p) > 2 || p.n > 0 }

// The write of the target is after the call.
func Target(p *P) { p.n = inc(p) }

func Inner(p *P) { p.in.v = inc(p) }

//lean:heap
type Q struct{ n, k int }

func touch(q *Q) *Q {
	q.n++
	return q
}

// The target is written after the call, and the read of the right side is of the
// node that the call gives.
func WholeTarget(p, q *Q) { *p = *touch(q) }

func OfResult(q *Q) int { return touch(q).n }

// The body of the if is after the call.
func Body(p *P) int {
	if inc(p) > 3 {
		return p.n
	}
	x := p.n
	return x + p.n
}

func Two(p *P) int { return inc(p) + inc(p) }

func inner(p *P) int { p.in.v += 2; return 7 }

// The target is the field that inner writes.
func SameField(p *P) { p.in.v = inner(p) }

//lean:ensures *x == 5
func set(x *int) { *x = 5 }

// The frame of hit does not have the field n.
//
//lean:requires p != nil
//lean:ensures p.n == 5 && result == 1
func hit(p *P) int { set(&p.n); return 1 }

func AfterHit(p *P) int { h := hit(p); return p.n + h }

// OtherField reads a field that hit does not write.
func OtherField(p *P) int { return p.k + hit(p) }

func (p *P) count() *P { p.n++; return p }

// Once only writes the place.
func Once(p *P) { p.count().k = 5 }

//lean:heap
type M struct {
	n, k int
	m    map[string]int
}

func (p *M) up() *M { p.n++; return p }

func newM() *M { return &M{k: 2, m: map[string]int{"a": 5, "b": 6}} }

// The functions below call up once (issue #1072).

func CommaOk() (int, bool, int) {
	p := newM()
	var v int
	var ok bool
	v, ok = p.up().m["a"]
	return v, ok, p.n
}

func CommaOkNew() (int, bool, int) { p := newM(); v, ok := p.up().m["c"]; return v, ok, p.n }

func AddOnce() (int, int) { p := newM(); p.up().k += 5; return p.k, p.n }

func IncOnce() (int, int) { p := newM(); p.up().k++; return p.k, p.n }

func DeleteOnce() (int, int) { p := newM(); delete(p.up().m, "a"); return len(p.m), p.n }
