// Package growsharetrusted calls //lean:trusted functions that append to
// memory with a second name (issue #980).
package growsharetrusted

import "bytes"

type P struct{ a []int }

//lean:trusted
func hidden(p *P) int { return len(append(p.a, 5)) }

//lean:trusted
func add(p *P) { p.a = append(p.a, 5) }

func two() ([]int, []int) {
	s := []int{1}
	return s, s[:0]
}

//lean:ensures true
func Hidden() int {
	x, y := two()
	p := &P{a: y}
	n := hidden(p)
	return x[0]*10 + n
}

//lean:ensures true
func Add() int {
	x, y := two()
	p := &P{a: y}
	add(p)
	return x[0]
}

// push appends through a buffer: the body has no append.
//
//lean:trusted
func (p *B) push() { bytes.NewBuffer(p.a).WriteByte(1) }

type B struct{ a []byte }

//lean:ensures true
func Buffer() byte {
	p := B{[]byte{5}}
	b := p.a
	p.a = p.a[:0]
	p.push()
	return b[0]
}
