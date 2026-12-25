package input

import (
	"sync"
	"sync/atomic"
)

type state struct {
	mu sync.Mutex
	n  int
}

type plain struct{ n int }

func (p *plain) set() { p.n = 3 }

type inner struct{ n int }

func (i *inner) set() { i.n = 1 }

type outer struct {
	a int
	*inner
}

// Each one is a value that the model does not have.
//
//lean:system
func Whole() {
	s := state{}
	s.mu.Lock()
	s = state{}
	p := plain{}
	p.set()
	p = plain{n: 1}
}

//lean:system
func RangeString() {
	n := 0
	for range "abc" {
		n++
	}
}

//lean:system
func RangeTarget() {
	xs := []int{0, 0}
	for xs[0] = range 3 {
	}
}

//lean:system
func BlankCopy() {
	var mu sync.Mutex
	_ = mu
}

//lean:system
func PromotedPointer() {
	o := &outer{}
	o.set()
}

type box struct {
	xs []int
	k  int
	s  string
}

func parts() ([]int, int) { return nil, 1 }

// Go writes the element of the old slice or map (issue #992).
//
//lean:system
func ReplacedTarget() {
	xs := []int{1, 2}
	xs, xs[0] = []int{9, 9}, 5
	ys := [][]int{{1}, {2}}
	ys[0], ys[0][0] = []int{9}, 5
	m := map[int]int{}
	m, m[1] = map[int]int{}, 5
	p := &box{xs: []int{1}}
	p.xs, p.xs[0] = []int{9}, 5
	xs, xs[0] = parts()
}

//lean:system
func SelectTargets() {
	ch := make(chan int, 1)
	ch <- 1
	bs := []bool{false, false}
	i := 0
	select {
	case i, bs[i] = <-ch:
	}
	p := &box{}
	is := []int{0}
	select {
	case is[p.k] = <-ch:
	}
}

// The loop changes the slice, or the index that gives it (issue #990).
//
//lean:system
func RangeChanged() {
	xs := []int{1, 2, 3}
	ch := make(chan []int, 1)
	for range xs {
		for xs = range ch {
		}
	}
	ys := [][]int{{1}, {2}}
	k := 0
	for range ys[k] {
		k = 1
	}
	m := map[int][]int{1: {4, 5, 6}}
	for range m[1] {
		delete(m, 1)
	}
}

// A loop variable with one local for each field (issue #949).
//
//lean:system
func RangeStruct() {
	ch := make(chan plain, 1)
	p := plain{}
	p.set()
	for p = range ch {
	}
	for q := range ch {
		q.set()
	}
	for _, r := range []plain{{1}} {
		r.set()
	}
	for s := (plain{}); s.n == 0; {
		s.set()
	}
}

// The model has a number for a string (issue #1023).
//
//lean:system
func StringAdd() {
	p := &box{}
	p.s += "b"
	s := "a"
	done := make(chan bool)
	go func() {
		s += "b"
		done <- true
	}()
	<-done
}

//lean:system
func (p *plain) Method() { p.n = 1 }

type shared struct {
	i    int
	j    int64
	xs   []int
	m    map[int]int
	ch   chan int
	js   chan int64
	n    atomic.Int64
	p    *int
	flag bool
}

func (c *shared) one() int { c.i = 1; return 9 }

func (c *shared) two() (int, bool) { c.i = 1; return 9, true }

func (c *shared) three(a, b int64) {}

// Go does not say if the read or the other operation is first.
//
//lean:system
func ReadAndOp() {
	x := 0
	c := &shared{xs: []int{0, 0}, m: map[int]int{}, ch: make(chan int, 1), js: make(chan int64, 1), p: &x}
	ok := false
	c.xs[c.i], ok = c.two()
	c.xs[c.i] = c.one()
	c.xs[0] = c.one()
	c.m[1] = c.one()
	*c.p = c.one()
	z := 0
	c.xs[c.i], z = c.one(), 1
	y, w := c.i, c.one()
	d := &shared{i: c.i, xs: []int{c.one()}}
	c.xs[c.i], ok = <-c.ch
	c.xs[c.i] = <-c.ch
	var a, b = c.i, <-c.ch
	var v int64
	u := v + atomic.AddInt64(&v, 1)
	v += c.n.Load()
	c.three(c.j, c.n.Load())
	if c.j == c.n.Load() {
	}
	for c.j < c.n.Load() {
	}
	c.js <- c.j + c.n.Load()
	c.n.Add(c.j + c.n.Load())
	m := map[int64]int64{c.j: c.n.Load()}
	t := !(c.flag && c.n.Load() == 1) == c.flag
	go c.three(c.j, c.n.Load())
	select {
	case c.js <- c.n.Load():
	}
	_, _, _, _, _, _, _, _, _, _ = ok, z, y, w, d.i, a, b, u, len(m), t
}

func (c *shared) pointer(p *int) {
	y, z := *p, c.one()
	_, _ = y, z
}

func (c *shared) both() (int, int64) { return c.i, c.n.Load() }

//lean:system
func ReturnReadAndOp() {
	c := &shared{}
	c.both()
	x := 1
	c.pointer(&x)
}

func twoNames() ([]int, []int) { xs := []int{1}; return xs, xs }

func inside() (map[int][]int, []int) {
	m := map[int][]int{1: {1}}
	return m, m[1]
}

func read(xs []int, ch chan int) { ch <- xs[0] }

func given(ch chan int) []int {
	xs := []int{1}
	go read(xs, ch)
	return xs
}

func captured(ch chan int) []int {
	xs := []int{1}
	go func() { ch <- xs[0] }()
	return xs
}

// The model would have two values for the elements.
//
//lean:system
func ReturnShared() {
	ch := make(chan int, 2)
	a, b := twoNames()
	m, c := inside()
	d := given(ch)
	e := captured(ch)
	_, _, _, _, _, _ = len(a), len(b), len(m), len(c), len(d), len(e)
}

// The two calls give two places (issue #1123).
//
//lean:system
func TwoPlaces() {
	var n atomic.Int64
	ch := make(chan int, 2)
	s := [][]int{{0}, {1, 1}, {2, 2}}
	s[n.Add(1)] = s[n.Add(1)][:1]
	s[n.Load()] = append(s[n.Load()], 5)
	s[n.Add(-1)] = s[(n.Add(-1))][1:]
	s[<-ch] = s[<-ch][:1]
}
