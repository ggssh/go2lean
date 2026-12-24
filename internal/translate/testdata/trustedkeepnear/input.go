// Package trustedkeepnear has //lean:trusted functions that keep a parameter in
// a form that is near to one that go2lean accepts (issue #911): a local
// variable that is not new, a move that leaves two names, a function that keeps
// what it gets. Each one is an error with the reason that the function keeps
// the parameter.
package trustedkeepnear

import (
	"container/list"
	"flag"
	"slices"
	"sort"
	"time"
)

type T struct {
	A, B [][]int
	L    *T
}

type G [][]int

// These put x in a local variable that has memory of q.

//lean:trusted
func Pairwise(q *T, x []int) {
	func(q *T, x []int) {
		h, k := make([][]int, 1), q.A
		k[0] = x
		_ = h
	}(q, x)
}

//lean:trusted
func PairwiseVar(q *T, x []int) {
	func(q *T, x []int) {
		var h, k = make([][]int, 1), q.A
		k[0] = x
		_ = h
	}(q, x)
}

//lean:trusted
func ArrayElement(q *T, x []int) {
	func(q *T, x []int) {
		var h [1][][]int
		h[0] = q.A
		h[0][0] = x
	}(q, x)
}

//lean:trusted
func StructField(q *T, x []int) {
	func(q *T, x []int) {
		var h T
		h.A = q.A
		h.A[0] = x
	}(q, x)
}

//lean:trusted
func StructValue(q *T, x []int) {
	func(q *T, x []int) {
		h := T{A: q.A}
		h.A[0] = x
	}(q, x)
}

//lean:trusted
func StructPlain(q *T, x []int) {
	func(q *T, x []int) {
		h := T{q.A, nil, nil}
		h.A[0] = x
	}(q, x)
}

//lean:trusted
func ArrayValue(q *T, x []int) {
	func(q *T, x []int) {
		h := [...][][]int{0: q.A}
		h[0][0] = x
	}(q, x)
}

//lean:trusted
func Converted(q *T, x []int) {
	func(q *T, x []int) {
		h := G(q.A)
		h[0] = x
	}(q, x)
}

//lean:trusted
func Sliced(q *T, x []int) {
	func(q *T, x []int) {
		h := (q.A[:1])
		h[0] = x
	}(q, x)
}

//lean:trusted
func Selected(q *T, x []int) {
	func(q *T, x []int) {
		h := first(q)
		h[0] = x
	}(q, x)
}

//lean:trusted
func first(q *T) [][]int { return q.A }

//lean:trusted
func Deref(q *[][]int, x []int) {
	func(q *[][]int, x []int) {
		h := *q
		h[0] = x
	}(q, x)
}

//lean:trusted
func Clipped(q *T, x []int) {
	func(q *T, x []int) {
		h := slices.Clip(q.A)
		h[0] = x
	}(q, x)
}

//lean:trusted
func Appended(q *T, x []int) {
	func(q *T, x []int) {
		h := append(q.A[:0], nil)
		h[0] = x
	}(q, x)
}

//lean:trusted
func Received(q *T, x []int) {
	func(q *T, x []int) {
		c := make(chan [][]int, 1)
		c <- q.A
		h := <-c
		h[0] = x
	}(q, x)
}

//lean:trusted
func ByList(q *T, x []int) {
	func(q *T, x []int) {
		l := list.New()
		l.PushBack(q.A)
		h := l.Front().Value.([][]int)
		h[0] = x
	}(q, x)
}

type setter struct{ a [][]int }

func (s *setter) set(a [][]int) { s.a = a }

//lean:trusted
func MethodValue(q *T, x []int) {
	func(q *T, x []int) {
		var h setter
		f := h.set
		f(q.A)
		h.a[0] = x
	}(q, x)
}

//lean:trusted
func Method(q *T, x []int) {
	func(q *T, x []int) {
		var h setter
		h.set(q.A)
		h.a[0] = x
	}(q, x)
}

//lean:trusted
func MethodExpr(q *T, x []int) {
	func(q *T, x []int) {
		var h setter
		(*setter).set(&h, q.A)
		h.a[0] = x
	}(q, x)
}

//lean:trusted
func PointerTo(q *T, x []int) {
	func(q *T, x []int) {
		var h [][]int
		p := &h
		*p = q.A
		h[0] = x
	}(q, x)
}

//lean:trusted
func Result(q *T, x []int) (n int) {
	func(q *T, x []int) {
		h, n := parts(q)
		h[n] = x
	}(q, x)
	return 1
}

//lean:trusted
func parts(q *T) ([][]int, int) { return q.A, 0 }

//lean:trusted
func Unnamed(q *T, x []int) {
	func(q *T, x []int) { func(h [][]int) { h[0] = x }(q.A) }(q, x)
}

//lean:trusted
func Variadic(q *T, x []int) {
	func(q *T, xs ...[]int) { q.A[0] = xs[0] }(q, x)
}

// These leave the memory in two places of q.

//lean:trusted
func Crossed(q *T) { func() { q.A, q.B = q.B, q.B }() }

//lean:trusted
func Copied(q *T) { func() { q.A = q.B }() }

//lean:trusted
func Element(q *T) { func() { q.A[0] = q.A[1] }() }

//lean:trusted
func Prefix(q *T) { func() { q.A = q.L.A }() }

//lean:trusted
func Pair(q *T) { func() { q.A, q.B = both(q.A) }() }

//lean:trusted
func both(a [][]int) ([][]int, [][]int) { return a, a }

//lean:trusted
func Wrapped(q *T) { func() { q.L = wrap(q.L) }() }

//lean:trusted
func wrap(l *T) *T { return &T{A: l.A, L: l} }

//lean:trusted
func Next(q *T) { func() { next(q).A = next(q).A[1:] }() }

//lean:trusted
func next(q *T) *T { return q.L }

//lean:trusted
func Mixed(q *T, p *T) {
	func() { q.A[0], p.B[0] = p.B[0], p.B[1] }()
}

//lean:trusted
func Local(q *T) {
	func() {
		h := T{A: q.A}
		h.A[0], h.B = h.B[0], h.A[:1]
	}()
}

// These give x to a function that keeps it.

var kept []int

//lean:trusted
func keepCmp(a, b []int) int { kept = a; return 0 }

//lean:trusted
func Callback(a [][]int) { slices.SortFunc(a, keepCmp) }

//lean:trusted
func keepAny[E any](a, b E) int { func() { s, _ := any(a).([]int); kept = s }(); return 0 }

//lean:trusted
func CallbackOf(a [][]int) { slices.SortFunc(a, keepAny[[]int]) }

//lean:trusted
func (q *T) keepCmp(a, b []int) int { q.A[0] = a; return 0 }

//lean:trusted
func CallbackMethod(q *T, a [][]int) { slices.SortFunc(a, q.keepCmp) }

//lean:trusted
func CallbackVar(a [][]int) {
	f := func(a, b []int) int { return 0 }
	f = func(a, b []int) int { kept = a; return 0 }
	slices.SortFunc(a, f)
}

//lean:trusted
func CallbackLess(q *T, x []int) { sort.Slice(q.B, func(i, j int) bool { q.A[0] = x; return false }) }

//lean:trusted
func Generic[E any](q *[]E, x E) { func() { (*q)[0] = x }() }

//lean:trusted
func Later(s []int) {
	f := func() { s[0] = 1 }
	g := (f)
	time.AfterFunc(1, g)
}

//lean:trusted
func LaterVar(s []int) {
	var f = func() { s[0] = 1 }
	var g func()
	g = f
	go g()
}

//lean:trusted
func Flag(s []int) { flag.Func("x", "", func(string) error { s[0] = 1; return nil }) }

//lean:trusted
func FlagVar(s *string) { flag.StringVar(s, "x", "", "") }

//lean:trusted
func Runs(s []int) { runs(func() { s[0] = 1 }) }

//lean:trusted
func runs(f func()) { go func() { f() }() }

//lean:trusted
func Holds(s []int) { holds(func() { s[0] = 1 }) }

//lean:trusted
func holds(f func()) {
	g := []func(){f}
	go g[0]()
}
