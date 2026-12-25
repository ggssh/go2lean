// Package summaryreject has calls that the summaries of functions reject
// (issue #88): the callee keeps the pointer or gives it back, the result is
// a place that the caller writes through, and returns that are not places
// of the parameters.
package summaryreject

type Node struct {
	Val  int
	Next *Node
}

type List struct {
	head *Node
}

type Box struct {
	items []int
	n     int
}

func self(p *Box) *Box {
	return p
}

func (b *Box) Self() *Box {
	return b
}

func (b *Box) Items() []int {
	return b.items
}

func reader(p *Box) func() int {
	return func() int { return p.n }
}

func get(p *Box) int {
	return p.n
}

func (b *Box) Init() *Box {
	b.n = 1
	return b
}

func (l *List) Front() *Node {
	return l.head
}

var global = Box{n: 1}

// KeptResult: the result is a second name for x.
func KeptResult() int {
	x := Box{n: 1}
	p := self(&x)
	x.n = 2
	return p.n
}

// KeptRecv: the same for a method on a value.
func KeptRecv() int {
	var x Box
	p := x.Self()
	x.n = 2
	return p.n
}

// SharedResult: the result shares the slice of x.
func SharedResult() int {
	x := Box{items: []int{1}}
	s := x.Items()
	x.items[0] = 2
	return s[0]
}

// Closure: the function value holds the pointer.
func Closure(b *Box) int {
	f := reader(b)
	b.n = 2
	return f()
}

// Deferred: the deferred call reads x after the writes.
func Deferred() int {
	x := Box{n: 1}
	defer get(&x)
	x.n = 2
	return x.n
}

// Global: a pointer to a variable of the package.
func Global() int {
	return get(&global)
}

// BorrowKept: a method that writes its receiver and gives it back.
func BorrowKept() int {
	var x Box
	p := x.Init()
	x.n = 3
	return p.n
}

// WriteThrough: a write through a place that a call gives.
func WriteThrough(l *List) int {
	n := l.Front()
	n.Val = 5
	return l.head.Val
}

// Captured: x is used by a function literal, so &x is not a move.
func Captured() (*Box, func() int) {
	x := Box{n: 1}
	f := func() int { return x.n }
	return &x, f
}

// Deferring: a function with a defer can write after the return.
func Deferring(l *List) *Node {
	defer func() { l.head.Val = 9 }()
	return l.head
}

// FromGlobal: a pointer to a variable of the package.
func FromGlobal() *Box {
	return &global
}

// Copied: the result has a use other than its length.
func Copied(xs []int) int {
	x := Box{items: []int{1}}
	copy(x.Items(), xs)
	return x.items[0]
}

// Length of a part of the result, which is not the result.
func Alias() int {
	x := Box{items: []int{1}}
	s := append(x.Items()[:0], 5)
	return s[0] + x.items[0]
}
