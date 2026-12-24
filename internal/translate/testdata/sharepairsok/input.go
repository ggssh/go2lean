// Package sharepairsok has values that share memory, or that could, and no
// write that a second name can see (issue #913): go2lean accepts them.
package sharepairsok

type box struct{ a, b []int }

type node struct {
	n    int
	next *node
}

// both gives one slice two times: the caller knows it.
func both() ([]int, []int) {
	s := make([]int, 1)
	return s, s
}

// split gives two parts of a slice.
func split(s []int, i int) (l, r []int) {
	return s[:i], s[i:]
}

// ReadBoth only reads.
//
//lean:ensures true
func ReadBoth() int {
	s, t := both()
	return s[0] + t[0]
}

// ReadParts only reads.
//
//lean:ensures true
func ReadParts() int {
	l, r := split([]int{1, 2, 3}, 1)
	return len(l) + r[0]
}

// OneName writes after the last use of the other name.
//
//lean:ensures true
func OneName() int {
	s, t := both()
	n := t[0]
	s[0] = 5
	return n + s[0]
}

// NewValue gives the other name a new value before the write.
//
//lean:ensures true
func NewValue() int {
	s, t := both()
	t = make([]int, 1)
	s[0] = 5
	return s[0] + t[0]
}

// Fields has a new slice in each field.
//
//lean:ensures true
func Fields() int {
	p := box{a: []int{1}, b: []int{1}}
	p.a[0] = 5
	return p.a[0] + p.b[0]
}

// List writes one node of a list of new nodes.
//
//lean:ensures true
func List() int {
	l := &node{n: 1, next: &node{n: 2}}
	l.n = 5
	return l.n + l.next.n
}

func fill(p, q *node, n int) {
	p.n = n
	q.n = n + 1
}

func pair() (*node, *node) { return &node{}, &node{} }

// Own has two results that share nothing.
//
//lean:ensures true
func Own() int {
	p, q := pair()
	fill(p, q, 3)
	return p.n + q.n
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

// Generic stores new values in a generic container.
//
//lean:ensures true
func Generic() int {
	s := &stack[[]int]{}
	s.push([]int{1})
	s.push([]int{2})
	s.items[0][0] = 5
	return s.items[1][0]
}

func rows(n int) [][]int {
	var out [][]int
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		out = append(out, make([]int, 1))
	}
	return out
}

// Rows writes one row of a table of new rows.
//
//lean:requires n > 1
//lean:ensures  true
func Rows(n int) int {
	t := rows(n)
	t[0][0] = 5
	return t[1][0]
}

func sum(ps ...*node) int {
	n := 0
	//lean:invariant true
	for _, p := range ps {
		n += p.n
	}
	return n
}

// Args gives the arguments of a ... parameter to a function that reads them.
//
//lean:ensures true
func Args() int {
	p, q := pair()
	p.n = 1
	return sum(p, q)
}

func setInts(xs ...int) int {
	xs[0] = 5
	return xs[0]
}

// Packed: Go makes a new slice for the arguments.
//
//lean:ensures true
func Packed() int {
	n := 1
	return setInts(n, 2) + n
}

func splitParts(p box) ([]int, []int) { return p.a, p.b }

// ArgParts: the two parts of the argument have memory of their own.
func ArgParts() int {
	a, b := splitParts(box{[]int{1}, []int{2}})
	a[0] = 5
	return b[0]
}

// Head has a new value from its own old one.
func Head() int {
	h := &node{n: 1, next: &node{n: 2}}
	h = h.next
	h.n = 5
	return h.n
}

type table struct {
	m map[string]int
	n int
}

func twoTables() (table, table) {
	t := table{map[string]int{}, 1}
	return t, t
}

// Copies: the write is not to the memory that the two values share.
func Copies() int {
	a, b := twoTables()
	a.n = 5
	return b.n*10 + a.n
}

type graph struct{ adj [][]int }

// Edge: each row has a new value from its own old one.
func (g *graph) Edge(a, b int) {
	if a < 0 || b < 0 || a >= len(g.adj) || b >= len(g.adj) {
		return
	}
	g.adj[a] = append(g.adj[a], b)
	g.adj[b] = append(g.adj[b], a)
}

type reuse struct{ a []int }

// The end of x[1:] is the end of x, an append to x[:i:i] makes a new
// slice, and append reads its arguments before it writes (issue #977).
//
//lean:ensures true
func ReuseTail() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[1:], 9)
	return b[1]
}

//lean:ensures true
func ReuseFull() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1:1], 9)
	return b[1]
}

//lean:ensures true
func ReuseFullTo(i int) int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:i:i], 9)
	return b[1]
}

//lean:ensures true
func ReuseRead() int {
	p := &reuse{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:0], b[2])
	return p.a[0]
}

func reuseTwo() ([]int, []int) {
	s := []int{1, 2, 3}
	return s, s
}

//lean:ensures true
func ReusePairRead() int {
	a, b := reuseTwo()
	a = append(a[:0], b[0])
	return a[0]
}

// A literal outside all functions, whose body ends with no return.
var Quiet = func(v []int) {}

var Steps = map[string]func(int) int{"a": func(n int) int { return n + 1 }}
