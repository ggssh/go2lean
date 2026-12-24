package app

type B struct{ s []int }

type P struct{ a, b B }

// F makes two fields of the same type share memory.
//
//lean:trusted
func F(p *P) { p.a.s = p.b.s }
