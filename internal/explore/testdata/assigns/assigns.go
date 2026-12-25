// Package assigns has the forms of assignment and arithmetic that the model
// had wrong. The end of the name says what Go does, and what the search must
// find: a program with OK panics if a value is not the one of Go.
package assigns

import (
	"math"
	"sync"
	"sync/atomic"
)

// _ = <-ch waits (issue #950).
//
//lean:system
func BlankReceiveDeadlock() {
	ch := make(chan int)
	_ = <-ch
}

// _ = xs[i] panics if there is no such element.
//
//lean:system
func BlankIndexPanic() {
	xs := []int{1}
	i := 1
	_ = xs[i]
}

//lean:system
func BlankAtomicOK() {
	var n atomic.Int64
	_ = n.Add(1)
	if n.Load() != 1 {
		panic("the Add did not run")
	}
}

// _ = x is a read of x.
//
//lean:system
func BlankReadRace() {
	x := 0
	done := make(chan int, 1)
	go func() {
		x = 1
		done <- 1
	}()
	_ = x
	<-done
}

type cell struct {
	mu sync.Mutex
	n  int
}

// _ = p of a pointer to a struct has no effect.
//
//lean:system
func BlankPointerOK() {
	c := &cell{}
	_ = c
	_ = &c.mu
	ch := make(chan int, 1)
	_ = ch
	c.n = 1
}

// The body cannot change the count of a range (issue #990).
//
//lean:system
func RangeCountOK() {
	n, last := 0, 0
	for i := range 4 {
		n++
		i += 10
		last = i
	}
	for i := range []int{7, 8, 9} {
		n++
		i++
		last += i
	}
	if n != 7 || last != 19 {
		panic("the iterations")
	}
}

// After a range with = the variable has the value of the last iteration.
//
//lean:system
func RangeAssignOK() {
	i, k, v := 9, 9, 9
	for i = range 3 {
	}
	for k = range 0 {
	}
	ch := make(chan int, 2)
	ch <- 5
	ch <- 6
	close(ch)
	for v = range ch {
	}
	if i != 2 || k != 9 || v != 6 {
		panic("the last value")
	}
}

// The indexes and the pointers of the left side are those of before the
// assignment (issue #992).
//
//lean:system
func ParallelIndexOK() {
	xs := []int{1, 2, 3}
	i := 0
	i, xs[i] = 2, 9
	m := map[int]int{}
	k := 1
	k, m[k] = 5, 7
	a, b := 0, 0
	p, q := &a, &b
	p, *p = q, 5
	*p = 6
	if xs[0] != 9 || xs[2] != 3 || i != 2 || m[1] != 7 || len(m) != 1 || k != 5 || a != 5 || b != 6 {
		panic("the place of an assignment")
	}
}

// Integers wrap at the size of their type (issue #993).
//
//lean:system
func WrapOK() {
	var u uint8
	u--
	var w uint = 0
	w -= 2
	s := int8(127)
	s++
	t := int16(-32768)
	t = -t
	x := math.MaxInt
	x = x + 1
	y := int32(1 << 30)
	y *= 4
	z := uint32(1 << 31)
	z = z * 3
	xs := []uint16{65535}
	xs[0]++
	c := &cell{n: math.MinInt}
	c.n--
	d := 5
	d = d - 7
	if u != 255 || w != math.MaxUint-1 || s != -128 || t != -32768 || x != math.MinInt {
		panic("wrap")
	}
	if y != 0 || z != 1<<31 || xs[0] != 0 || c.n != math.MaxInt || d != -2 {
		panic("wrap")
	}
}

//lean:system
func AtomicWrapOK() {
	var n atomic.Int32
	n.Store(math.MaxInt32)
	if n.Add(1) != math.MinInt32 {
		panic("Int32")
	}
	var m int64 = math.MinInt64
	if atomic.AddInt64(&m, -1) != math.MaxInt64 {
		panic("Int64")
	}
}

type in struct {
	n  int
	mu sync.Mutex
}

func (i *in) set() {
	i.mu.Lock()
	i.n = 7
	i.mu.Unlock()
}

type mid struct {
	b, c int
	in
}

type out struct {
	a int
	k sync.Mutex
	mid
}

// The receiver of a promoted method is the embedded struct (issue #951).
//
//lean:system
func PromotedOK() {
	o := &out{}
	o.set()
	if o.a != 0 || o.mid.b != 0 || o.mid.c != 0 || o.mid.in.n != 7 {
		panic("the receiver")
	}
}

// The method locks a lock that main has.
//
//lean:system
func PromotedDeadlock() {
	o := &out{}
	o.mid.in.mu.Lock()
	o.set()
}

func pair() (int, int) { return 1, 7 }

func other(p *int) (*int, int) { return p, 7 }

func intArray() (int, [2]int) { return 5, [2]int{8, 9} }

// The index and the pointer of a target have the values of before the call,
// the receive and the lookup, and the targets get their values in order.
//
//lean:system
func CallTargetsOK() {
	xs := []int{0, 0}
	i := 0
	i, xs[i] = pair()
	if i != 1 || xs[0] != 7 || xs[1] != 0 {
		panic("the index is the new one")
	}
	a, b := 0, 0
	p := &a
	p, *p = other(&b)
	if a != 7 || b != 0 || *p != 0 {
		panic("the pointer is the new one")
	}
	c := [2]int{1, 2}
	c[0], c = intArray()
	if c[0] != 8 {
		panic("the order")
	}
}

//lean:system
func CommaOkTargetsOK() {
	ch := make(chan int, 1)
	ch <- 1
	bs := []bool{false, false}
	i := 0
	i, bs[i] = <-ch
	if !bs[0] || bs[1] || i != 1 {
		panic("the receive")
	}
	m := map[int]int{1: 0}
	bs[0] = false
	i, bs[i] = m[i]
	if bs[0] || !bs[1] || i != 0 {
		panic("the lookup")
	}
}

// Parts of an array, and two elements of a slice of slices, are not in a slice
// that the statement replaces.
//
//lean:system
func PartTargetsOK() {
	a := [2]int{1, 2}
	a, a[0] = [2]int{9, 9}, 5
	if a[0] != 5 || a[1] != 9 {
		panic("the array")
	}
	xs := [][]int{{1}, {2}}
	xs[0], xs[1] = []int{2}, []int{1}
	xs[0][0], xs[0] = 6, []int{4}
	if xs[0][0] != 4 || xs[1][0] != 1 {
		panic("the slices")
	}
	h := &hasChan{xs: []int{1, 2}}
	h.k, h.xs[h.k] = 1, 5
	if h.k != 1 || h.xs[0] != 5 || h.xs[1] != 2 {
		panic("the fields")
	}
}

// var a, b = f() and var v, ok = <-ch (issue #1022).
//
//lean:system
func VarPairOK() {
	var a, b = pair()
	ch := make(chan int, 1)
	ch <- 3
	var v, ok = <-ch
	if a != 1 || b != 7 || v != 3 || !ok {
		panic("a value is missing")
	}
}

type hasChan struct {
	ch chan int
	xs []int
	k  int
}

// The channel of a range is computed once (issue #990).
//
//lean:system
func RangeChanOK() {
	ch, empty := make(chan int, 2), make(chan int)
	ch <- 1
	ch <- 2
	close(ch)
	close(empty)
	n := 0
	for range ch {
		n++
		ch = empty
	}
	h := &hasChan{ch: make(chan int, 2)}
	h.ch <- 1
	h.ch <- 2
	close(h.ch)
	for range h.ch {
		n++
		h.ch = empty
	}
	last := make(chan int, 2)
	last <- 1
	last <- 2
	close(last)
	chs := []chan int{last, empty}
	i := 0
	for range chs[i] {
		n++
		i = 1
	}
	if n != 6 {
		panic("another channel")
	}
}

type point struct{ x, y int }

// The index of the first target of a case has the ok of before the select, and
// the zero value of a closed channel is there before the writes.
//
//lean:system
func SelectTargetsOK() {
	ch := make(chan int, 1)
	ch <- 7
	m := map[bool]int{}
	ok := false
	select {
	case m[ok], ok = <-ch:
	}
	if len(m) != 1 || m[false] != 7 || !ok {
		panic("the index is the new one")
	}
	b := true
	bs := make(chan bool, 1)
	bs <- false
	select {
	case b, b = <-bs:
	}
	if !b {
		panic("the order")
	}
	done := make(chan point)
	close(done)
	ps := []point{{5, 6}}
	select {
	case ps[0], ok = <-done:
	}
	if ps[0] != (point{}) || ok {
		panic("the zero value")
	}
}

type counter struct {
	n    int
	m    int64
	hits atomic.Int64
	ch   chan int
	xs   []int
	a    [2]int
}

func (c *counter) add(d int) int {
	c.n += d
	return c.n
}

// Go has an order here: an operand is before its call, its receive or its
// atomic operation, and the left side of && and || before the right side.
//
//lean:system
func OrderOK() {
	c := &counter{ch: make(chan int, 1), xs: []int{3, 4}}
	c.n = c.add(c.n + 1)
	c.a[1] = c.add(c.xs[0])
	c.m = 4
	c.hits.Add(c.m)
	c.ch <- c.n
	c.n = <-c.ch
	if c.n != 4 || c.a[1] != 4 {
		panic("the operands")
	}
	if c.n == 4 && c.hits.Load() != 4 || c.hits.Add(1) != 5 && c.n == 4 {
		panic("the conditions")
	}
	var x int64 = 2
	y := atomic.AddInt64(&x, 1) + atomic.AddInt64(&x, 1)
	if y != 7 {
		panic("the atomic operations")
	}
}

func make2() ([]int, []int, int) {
	xs, ys := []int{1}, []int{2}
	return xs, ys, xs[0]
}

// The loop deletes from another map, and the two slices are not one.
//
//lean:system
func NoAliasOK() {
	a, b, n := make2()
	a[0] = 5
	m := map[int][]int{0: {1}, 1: {2, 3}}
	xs := []int{0, 1}
	for i := range xs {
		delete(m, xs[i])
		n++
	}
	if b[0] != 2 || n != 3 || len(m) != 0 {
		panic("two names")
	}
}

// The same place on both sides, and a place with an atomic call that Go makes
// once (issue #1123).
//
//lean:system
func SamePlaceOK() {
	var n atomic.Int64
	i := 1
	s := [][]int{{0}, {1, 1}, {2, 2}}
	s[i] = append(s[i], 7)
	s[i] = s[i][1:]
	s[len(s)-1] = s[len(s)-1][:1]
	s[n.Add(1)][0]++
	if len(s[1]) != 2 || s[1][0] != 2 || s[1][1] != 7 || len(s[2]) != 1 || n.Load() != 1 {
		panic("two places")
	}
}
