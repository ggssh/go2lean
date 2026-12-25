// Package growshareok has functions that append to the slice of a caller
// that has another name for its memory, and no name is longer than the slice
// (issue #980): the append writes past each one.
package growshareok

type P struct{ a, b []int }

func (p *P) add(v int) { p.a = append(p.a, v) }

func (p *P) pop() { p.a = p.a[:len(p.a)-1] }

func Add() int {
	p := &P{a: []int{1}}
	b := p.a
	p.add(5)
	return b[0]
}

// Cut appends nothing after the cut.
func Cut() int {
	p := &P{a: []int{1, 2}}
	b := p.a
	p.pop()
	return b[1] + len(p.a)
}

// write reads a part of xs, and does not cut p.a.
func (p *P) write(xs []int, n int) { p.a = append(p.a, xs[:n]...) }

func Part() int {
	p := &P{a: []int{1}}
	b := p.a
	p.write([]int{3, 4}, 1)
	return b[0]*10 + len(p.a)
}

func Range() int {
	p := &P{a: []int{1, 2}}
	n := 0
	//lean:invariant true
	for _, x := range p.a {
		p.add(x)
		n += x
	}
	return n*10 + len(p.a)
}

// Alone: the slice that was cut has no other name.
func Alone() int {
	p := &P{a: []int{1, 2}}
	p.pop()
	p.add(5)
	p.pop()
	p.add(6)
	return p.a[1]
}

func appended(s []int) []int { return append(s, 5) }

func length(s []int) int {
	s = appended(s)
	return len(s)
}

func Whole() int {
	x := []int{1, 2}
	n := length(x) + length(x[1:])
	return x[1]*10 + n
}

// parts reads parts of the slices that it appends to, and cuts none.
func (p *P) parts() {
	p.a = append(p.a, p.a[:1]...)
	p.a = append(p.a, len(p.a[:1]))
}

func Parts() int {
	p := &P{a: []int{1}}
	b := p.a
	p.parts()
	return b[0]*10 + len(p.a)
}

// next drops the first element: the end of the slice does not change.
func (p *P) next(v int) {
	p.a = p.a[1:]
	p.a = append(p.a, v)
}

func Next() int {
	p := &P{a: []int{1, 2}}
	b := p.a
	p.next(6)
	return b[1]*10 + p.a[1]
}

// Own cuts a slice of its own.
func (p P) own() int {
	p.a = []int{3}
	p.a = p.a[:0]
	p.a = append(p.a, 5)
	return p.a[0]
}

func Own() int {
	p := P{a: []int{1}}
	return p.own()*10 + p.a[0]
}
