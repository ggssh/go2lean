// Package growsharereject has appends to a slice that is shorter than
// another name of its memory, where a called function makes the append (issue
// #980). In Go the append writes an element that the other name sees; the
// model has two copies.
package growsharereject

import "strconv"

type P struct{ a, b []int }

func (p *P) add(v int) { p.a = append(p.a, v) }

func (p *P) reset() { p.a = p.a[:0] }

func (p *P) set(v int) {
	p.a = p.a[:0]
	p.a = append(p.a, v)
}

func (p *P) deep(v int) {
	p.reset()
	p.add(v)
}

func Cut() int {
	p := &P{a: []int{1}}
	b := p.a
	p.a = p.a[:0]
	p.add(5)
	return b[0]
}

// Set cuts and appends in one call: it writes the element.
func Set() int {
	p := &P{a: []int{1}}
	b := p.a
	p.set(5)
	return b[0]
}

func Deep() int {
	p := &P{a: []int{1}}
	b := p.a
	p.deep(5)
	return b[0]
}

func push(s *[]int, v int) { *s = append(*s, v) }

func Field() int {
	p := &P{a: []int{1}}
	b := p.a
	p.a = p.a[:0]
	push(&p.a, 5)
	return b[0]
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

func Generic() int {
	s := &stack[int]{items: []int{1}}
	b := s.items
	s.items = s.items[:0]
	s.push(5)
	return b[0]
}

// Copy: q is a copy of *t, and its slice is shorter.
func Copy() int {
	t := &P{a: []int{1}}
	q := *t
	q.reset()
	q.add(5)
	return t.a[0]
}

func two() ([]int, []int) {
	s := []int{1}
	return s, s[:0]
}

func Results() int {
	x, y := two()
	p := &P{a: y}
	p.add(5)
	return x[0]
}

func addRead(p *P, b []int) int {
	p.add(5)
	return b[0]
}

// Argument: the call that appends reads the other name.
func Argument() int {
	p := &P{a: []int{1}}
	b := p.a
	p.a = p.a[:0]
	return addRead(p, b)
}

// Range: the loop reads the elements that the appends write.
func Range() int {
	p := &P{a: []int{1, 2}}
	n := 0
	//lean:invariant true
	for i, x := range p.a {
		if i == 0 {
			p.reset()
			p.add(5)
			p.add(6)
		}
		n = x
	}
	return n
}

// The functions below write no parameter that the caller gets back, but
// they append to its memory.

func appended(s []int) []int { return append(s, 5) }

func length(s []int) int {
	s = appended(s)
	return len(s)
}

func Local() int {
	x, y := two()
	n := length(y)
	return x[0]*10 + n
}

func (p P) grow() int {
	p.a = append(p.a, 5)
	return len(p.a)
}

func Value() int {
	x, y := two()
	p := P{a: y}
	n := p.grow()
	return x[0]*10 + n
}

func inLiteral(p *P) int {
	return func() int {
		var q P
		q.a = p.a
		q.a = append(q.a, 5)
		return len(q.a)
	}()
}

func Literal() int {
	x, y := two()
	p := &P{a: y}
	n := inLiteral(p)
	return x[0]*10 + n
}

type appender interface{ App([]int) []int }

type num struct{ n int }

func (e num) App(b []int) []int { return append(b, e.n) }

func Interface(i appender) int {
	x, y := two()
	y = i.App(y)
	return x[0]*10 + len(y)
}

func growAll(ps ...P) int {
	n := 0
	//lean:invariant true
	for _, p := range ps {
		n += p.grow()
	}
	return n
}

// Packed: each argument of a ... parameter.
func Packed() int {
	x, y := two()
	n := growAll(P{}, P{a: y})
	return x[0]*10 + n
}

// Literal arguments, results as arguments and parts as arguments.

func LiteralArg() int {
	x, y := two()
	n := P{a: y}.grow()
	return x[0]*10 + n
}

func ResultArg() int {
	x, y := two()
	n := length(whole(y))
	return x[0]*10 + n
}

func whole(s []int) []int { return s }

// InFunc: the call is in a function literal.
func InFunc() int {
	x, y := two()
	n := func() int { return P{a: y}.grow() }()
	return x[0]*10 + n
}

func pair() P {
	s := []int{1}
	return P{a: s[:0], b: s}
}

func (p P) growRead() int {
	p.a = append(p.a, 5)
	return p.b[0]
}

// OneArg: the two names are in one argument.
func OneArg() int { return pair().growRead() }

func Part() int {
	x := []int{1, 2}
	n := length(x[:1])
	return x[1]*10 + n
}

func (p *P) part() int { return length(p.a[:1]) }

func RangeLiteral() int {
	x := []int{1, 2}
	n := 0
	//lean:invariant true
	for i, v := range x {
		if i == 0 {
			n = P{a: x[:1]}.grow()
		}
		n += v * 10
	}
	return n
}

// A cut and an append in the function that has a copy of the caller's value.

func (p P) cut() int {
	p.a = p.a[:0]
	p.a = append(p.a, 5)
	return len(p.a)
}

func cutArray(s [2][]int) int {
	s[0] = s[0][:0]
	s[0] = append(s[0], 5)
	return len(s[0])
}

func (p P) cutGrow() int {
	p.a = p.a[:0]
	return p.grow()
}

type B struct{ b []byte }

func (p B) format() int {
	p.b = p.b[:0]
	p.b = strconv.AppendInt(p.b, 7, 10)
	return len(p.b)
}

func twoBytes() ([]byte, []byte) {
	s := []byte{1}
	return s, s[:0]
}

func (p *B) formatPtr() { p.b = strconv.AppendInt(p.b, 7, 10) }

func Format() int {
	x, y := twoBytes()
	p := &B{b: y}
	p.formatPtr()
	return int(x[0])
}

func FuncValue(g func([]int) int) int {
	x, y := two()
	n := g(y)
	return x[0]*10 + n
}

func same() ([]int, []int) {
	s := []int{1}
	return s, s
}

// After appends and then cuts: the check of the call has no order.
func (p P) after() int {
	p.a = append(p.a, 5)
	p.a = p.a[:1]
	return len(p.a)
}

func After() int {
	x, y := same()
	n := P{a: y}.after()
	return x[0]*10 + n
}
