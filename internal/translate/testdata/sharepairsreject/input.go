// Package sharepairsreject has writes to memory that has two names, where
// both names come from a third one (issue #913). In Go each write is seen
// through both names; the model has two copies.
package sharepairsreject

import "cmp"

type T struct{ s []int }

type P struct{ a, b []int }

type N struct{ n int }

func two() (a, b []int) {
	s := make([]int, 1)
	return s, s
}

func Results() int {
	s, t := two()
	s[0] = 5
	return t[0]
}

func inStruct() ([]int, T) {
	s := make([]int, 1)
	return s, T{s}
}

func InStruct() int {
	s, t := inStruct()
	s[0] = 5
	return t.s[0]
}

func sub() ([]int, []int) {
	s := make([]int, 2)
	return s, s[:1]
}

func SubSlice() int {
	s, t := sub()
	s[0] = 5
	return t[0]
}

func parts() ([]int, []int) {
	s := make([]int, 2)
	return s[:1], s[1:]
}

// Append writes the memory of the other part.
func Append() int {
	s, t := parts()
	s = append(s, 5)
	return t[0] + len(s)
}

func fields() P {
	s := make([]int, 1)
	return P{s, s}
}

func Fields() int {
	p := fields()
	p.a[0] = 5
	return p.b[0]
}

func pointers() (*N, *N) {
	s := &N{}
	return s, s
}

func Pointers() int {
	s, t := pointers()
	s.n = 5
	return t.n
}

func maps() (map[int]int, map[int]int) {
	m := map[int]int{}
	return m, m
}

func Maps() int {
	s, t := maps()
	s[1] = 5
	return t[1]
}

func dup(s []int) ([]int, []int) { return s, s }

func Argument() int {
	s, t := dup(make([]int, 1))
	s[0] = 5
	return t[0]
}

func through() ([]int, []int) {
	a, b := two()
	return b, a
}

func Through() int {
	s, t := through()
	s[0] = 5
	return t[0]
}

func id(s []int) []int { return s }

func ids() ([]int, []int) {
	s := make([]int, 1)
	return id(s), id(s)
}

func Ids() int {
	s, t := ids()
	s[0] = 5
	return t[0]
}

func Locals() int {
	v := make([]int, 1)
	s, t := v, v
	s[0] = 5
	return t[0]
}

func Literal() int {
	v := make([]int, 1)
	p := P{v, v}
	p.a[0] = 5
	return p.b[0]
}

func Elements() int {
	v := make([]int, 1)
	p := [][]int{v, v}
	p[0][0] = 5
	return p[1][0]
}

func table() [][]int {
	v := make([]int, 1)
	var out [][]int
	//lean:invariant true
	for range 2 {
		out = append(out, v)
	}
	return out
}

func Table() int {
	p := table()
	p[0][0] = 5
	return p[1][0]
}

func set(p *P) {
	v := make([]int, 1)
	p.a, p.b = v, v
}

func Set() int {
	p := &P{}
	set(p)
	p.a[0] = 5
	return p.b[0]
}

func Loop() int {
	s, t := two()
	n := 0
	//lean:invariant true
	//lean:decreases 2 - i
	for i := 0; i < 2; i++ {
		n += t[0]
		s[0] = 5
	}
	return n
}

func bump(s []int) int {
	s[0]++
	return s[0]
}

func Call() int {
	s, t := two()
	n := bump(s)
	return n + t[0]
}

func pair2(s, t []int) int {
	s[0] = 5
	return t[0]
}

func Arguments() int {
	s, t := two()
	return pair2(s, t)
}

func reader() ([]int, func() int) {
	s := make([]int, 1)
	return s, func() int { return s[0] }
}

func Captured() int {
	s, f := reader()
	s[0] = 5
	return f()
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

func Generic() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	s.push(v)
	s.items[0][0] = 5
	return s.items[1][0]
}

func GenericArg() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	v[0] = 5
	return s.items[0][0]
}

func setAll(xs ...[]int) { xs[0][0] = 5 }

// Variadic: the caller sees the write behind an argument.
func Variadic() int {
	s := make([]int, 1)
	setAll(s)
	return s[0]
}

type twin interface{ Twin() ([]int, []int) }

type own struct{ n int }

func (o own) Twin() ([]int, []int) {
	s := make([]int, o.n)
	return s, s
}

func Interface(t twin) int {
	a, b := t.Twin()
	a[0] = 5
	return b[0]
}

func apply(f func() ([]int, []int)) int {
	a, b := f()
	a[0] = 5
	return b[0]
}

func Value() int { return apply(two) }

func FuncLit() int {
	return apply(func() ([]int, []int) {
		s := make([]int, 1)
		return s, s
	})
}

// The variables of the package start with pairs.
var base = []int{0}

var left, right = base, base

func Globals() int {
	left[0] = 5
	return right[0]
}

var one = []int{0}

var both = P{one, one}

func GlobalFields() int {
	both.a[0] = 5
	return both.b[0]
}

func (t T) get() int { return t.s[0] }

func methodValue() (T, func() int) {
	t := T{[]int{1}}
	return t, t.get
}

func MethodValue() int {
	t, f := methodValue()
	t.s[0] = 5
	return f()
}

func Or() int {
	a, b := &N{}, &N{n: 1}
	x, y := cmp.Or(a, b), cmp.Or(a, b)
	x.n = 5
	return y.n
}

func (s *stack[T]) pushAll(vs ...T) { s.items = append(s.items, vs...) }

func GenericVariadic() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.pushAll(v, v)
	s.items[0][0] = 5
	return s.items[1][0]
}

func fieldPtr() (*N, *int) {
	e := &N{}
	return e, &e.n
}

func FieldPointer() int {
	p, q := fieldPtr()
	p.n = 5
	return *q
}

func ElemPointer() int {
	p, q := func() ([]int, *int) {
		t := make([]int, 2)
		return t, &t[1]
	}()
	p[1] = 5
	return *q
}

var makeTwo = twoValue

func twoValue() ([]int, []int) {
	s := make([]int, 1)
	return s, s
}

func PackageValue() int {
	a, b := makeTwo()
	a[0] = 5
	return b[0]
}

func split(p P) ([]int, []int) { return p.a, p.b }

// ArgParts: the two names are two parts of one argument.
func ArgParts() int {
	s := make([]int, 1)
	a, b := split(P{s, s})
	a[0] = 5
	return b[0]
}

func applyParts(f func(P) ([]int, []int)) int {
	s := make([]int, 1)
	a, b := f(P{s, s})
	a[0] = 5
	return b[0]
}

func applyFields(f func(P) ([]int, []int)) int {
	a, b := f(fields())
	a[0] = 5
	return b[0]
}

// rotate: the pair is there after more than one pass.
func rotate(n int) ([]int, []int) {
	a, b, c, d := []int{1}, []int{2}, []int{3}, []int{4}
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		b = c
		c = d
		d = a
	}
	return a, b
}

func Rotate() int {
	a, b := rotate(3)
	a[0] = 5
	return b[0]
}

func stop(n int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		b = a
		if i > 0 {
			break
		}
		b = []int{3}
	}
	return a, b
}

func Break() int {
	a, b := stop(2)
	a[0] = 5
	return b[0]
}

func pick(n int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	switch n {
	case 1:
		b = a
	case 2:
		b = []int{3}
	}
	return a, b
}

func Switch() int {
	a, b := pick(1)
	a[0] = 5
	return b[0]
}

// Early calls a function that calls one that is declared after it.
func Early() int {
	a, b := early1()
	a[0] = 5
	return b[0]
}

func early1() ([]int, []int) { return early2() }

func early2() ([]int, []int) { return two() }

func Copy() int {
	s := [][]int{{1}, {2}}
	t := make([][]int, 2)
	copy(t, s)
	s[0][0] = 5
	return t[0][0]
}

// ResultParts: the parts of the argument share memory with each other.
func ResultParts() int {
	a, b := split(fields())
	a[0] = 5
	return b[0]
}

func rows(n int) ([][]int, []int) {
	s := []int{1}
	var r [][]int
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		r = append(r, s)
	}
	return r, s
}

// Index: the assignment changes one row, and it is not known which one.
func Index(i int) int {
	r, s := rows(2)
	if i < 0 || i >= len(r) {
		return 0
	}
	r[i] = []int{9}
	s[0] = 5
	return r[1][0]
}

func skip(xs []int) ([]int, []int) {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	for _, x := range xs {
		b = a
		if x > 0 {
			continue
		}
		b = []int{3}
	}
	return a, b
}

func Continue() int {
	a, b := skip([]int{0, 1})
	a[0] = 5
	return b[0]
}

func (p *P) swap() { p.a, p.b = p.b, p.a }

func withField() (P, []int) {
	s := []int{1}
	return P{s, []int{2}}, s
}

// Moved: the call moves the shared memory to the other field.
func Moved() int {
	p, s := withField()
	p.swap()
	p.b[0] = 5
	return s[0]
}

func rowOf(n int) ([][]int, []int) {
	r := [][]int{{1}, {2}, {3}}
	l := r[0]
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n && i < len(r); i++ {
		l = r[i]
	}
	return r, l
}

func LoopRow() int {
	r, l := rowOf(2)
	r[1][0] = 5
	return l[0]
}

func repeat(x [][]int) (o [][]int) {
	//lean:invariant true
	for range 2 {
		//lean:invariant true
		for _, r := range x {
			o = append(o, r)
		}
	}
	return
}

func Passes() int {
	a := repeat([][]int{{0}})
	a[0][0] = 5
	return a[1][0]
}

func noDefault(k int) P {
	s := make([]int, 1)
	switch k {
	case 0:
		return P{a: s}
	case 1:
		return P{b: s}
	}
	return P{s, s}
}

func NoDefault() int {
	p := noDefault(2)
	p.a[0] = 5
	return p.b[0]
}

func fill[T any](a []T, v T) {
	//lean:invariant true
	for i := range a {
		a[i] = v
	}
}

func GenericFill() int {
	a := make([][]int, 2)
	fill(a, []int{1})
	a[0][0] = 5
	return a[1][0]
}

type grid struct{ rows [][]int }

func (g *grid) set(i, j, v int) { g.rows[i][j] = v }

// Deep: the callee writes three levels behind its argument.
func Deep() int {
	r := []int{1}
	g := &grid{rows: [][]int{r}}
	g.set(0, 0, 5)
	return r[0]
}

func DeepCopy() int {
	g := &grid{rows: [][]int{{1}}}
	r := g.rows[0]
	g.set(0, 0, 5)
	return r[0]
}

func setCube(g [][][]int, v int) { g[0][0][0] = v }

func Cube() int {
	g := [][][]int{{{1}}}
	r := g[0][0]
	setCube(g, 5)
	return r[0]
}

type tool[T any] struct{ n T }

func (t *tool[T]) add(a []T, v T) []T { return append(a, v) }

// GenericAppend: each append writes the same element.
func GenericAppend() int {
	t := &tool[int]{}
	a := make([]int, 1, 4)
	b := t.add(a, 2)
	c := t.add(a, 3)
	return b[1]*10 + c[1]
}

type kept struct {
	a []int
	m map[string]int
}

// fill gives the caller s, and then writes it through its other name.
func (k *kept) fill() {
	s, t := two()
	k.a = s
	t[0] = 5
}

func (k *kept) fillMap() {
	s, t := twoMaps()
	k.m = s
	t["x"] = 5
}

func twoMaps() (map[string]int, map[string]int) {
	m := map[string]int{}
	return m, m
}

func fillRow(rows [][]int) {
	s, t := two()
	rows[0] = s
	t[0] = 5
}

func pushRow(st *stack[[]int]) {
	s, t := two()
	st.push(s)
	t[0] = 5
}

func fillTwo(p, q *kept) {
	s, t := two()
	p.a = s
	t[0] = 5
	q.a = []int{t[0]}
}

func rowPair() [][]int {
	s := []int{1}
	return [][]int{{0}, s, s}
}

// Shifted: b[0] is x[1], which has the memory of x[2].
func Shifted() int {
	x := rowPair()
	b := x[1:]
	u, v := b[0], x[2]
	u[0] = 5
	return v[0]
}

func ContinuePair() int {
	a, b := []int{1}, []int{2}
	//lean:invariant true
	for i := range 2 {
		if i == 0 {
			a, b = dup(make([]int, 1))
			continue
		}
		a[0] = 5
	}
	return b[0]
}

// The function of a literal gets the variables by their addresses.
func LiteralWrites() int {
	a, b := two()
	n := 0
	f := func() {
		a[0] = 5
		n++
	}
	f()
	return b[0] + n
}

func LiteralSets() int {
	var a, b []int
	f := func() { a, b = two() }
	f()
	a[0] = 5
	return b[0]
}

func LiteralStores() int {
	var a []int
	f := func() {
		s, t := two()
		a = s
		t[0] = 5
	}
	f()
	return a[0]
}

// An append to x[:i] writes the elements of x from i (issue #977).
func Reuse() int {
	p := &P{a: []int{0}}
	b := p.a
	p.a = append(p.a[:0], 5)
	return b[0]
}

func ReusePart() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1], 9)
	return b[1]
}

func ReuseRow() int {
	r := [][]int{{1}}
	b := r[0]
	r[0] = append(r[0][:0], 5)
	return b[0]
}

func ReuseStruct() int {
	p := &P{a: []int{1}}
	q := *p
	p.a = append(p.a[:0], 5)
	return q.a[0]
}

func ReusePair() int {
	a, b := two()
	a = append(a[:0], 5)
	return b[0] + len(a)
}

func ReuseNew() int {
	p := &P{a: []int{1}}
	b := p.a
	x := append(p.a[:0], 5)
	return b[0] + len(x)
}

type reuseNode struct{ n int }

type reuseNodes struct{ a []*reuseNode }

func newReuseNode(n int) *reuseNode { return &reuseNode{n: n} }

func ReusePointers() int {
	x := newReuseNode(1)
	p := &reuseNodes{}
	p.a = append(p.a, x)
	b := p.a
	y := newReuseNode(5)
	p.a = append(p.a[:0], y)
	return b[0].n
}

func ReuseResult() int {
	p := fields()
	p.a = append(p.a[:0], 5)
	return p.b[0]
}

func ReuseParen() int {
	p := &P{a: []int{1}}
	b := p.a
	p.a = append((p.a[:0]), 5)
	return b[0]
}

func ReuseCap() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:1:2], 9)
	return b[1]
}

func ReuseTwice() int {
	p := &P{a: []int{1, 2, 3}}
	b := p.a
	p.a = append(p.a[:2][1:], 5)
	return b[2]
}
