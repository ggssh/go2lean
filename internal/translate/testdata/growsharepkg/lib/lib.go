// Package lib has functions that append to memory of the caller (issue #980).
package lib

type P struct{ A, B []int }

func (p *P) Add(v int) { p.A = append(p.A, v) }

func (p *P) Set(v int) {
	p.A = p.A[:0]
	p.Add(v)
}

func (p P) Grow() int {
	p.A = append(p.A, 5)
	return len(p.A)
}
