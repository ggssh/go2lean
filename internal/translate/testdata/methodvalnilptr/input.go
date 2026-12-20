package main

type nilSelNode struct{ n int }

func (v nilSelNode) get() int { return v.n }

func nilValueReceiverMethodValue() int {
	var p *nilSelNode
	f := p.get // panics HERE, before any call
	_ = f
	return 1 // unreachable in Go
}

// A method value of a pointer with a value receiver copies *p when it is made.
func methodValueOfPointer(n int) int {
	p := &nilSelNode{n}
	f := p.get
	p.n = 0
	return f()
}
