package recursionreject

import (
	"sort"
	"time"
)

//lean:ensures result == 1
func NoMeasure(n int) int { return NoMeasure(n - 1) }

//lean:decreases n
func OneMeasure(n int) int { return other(n - 1) }

func other(n int) int { return OneMeasure(n - 1) }

//lean:decreases n
func NotRecursive(n int) int { return n }

//lean:decreases n
//lean:decreases n
func Two(n int) int { return Two(n - 1) }

//lean:decreases n > 0
func NotInt(n int) int { return NotInt(n - 1) }

//lean:decreases r
func NamesResult(n int) (r int) { return NamesResult(n - 1) }

//lean:decreases entry(n)
func Entry(n int) int { return Entry(n - 1) }

//lean:decreases n
//lean:may_panic
func MayPanic(n int) int {
	if n == 0 {
		return 1
	}
	return MayPanic(n)
}

//lean:decreases n
func Bad(n int) int { return Bad(n) }

func between(n int) int { return Bad(n) }

//lean:may_panic
//lean:ensures result == 5
func Caller(n int) int { return between(n) }

//lean:decreases n
//lean:trusted
func Trusted(n int) int { return Trusted(n - 1) }

//lean:decreases n
func Generic[T any](x T, n int) T { return Generic(x, n-1) }

//lean:ensures result == 1
func NoParams() int { return NoParams() }

//lean:decreases n
func Value(n int) int {
	f := Value
	return f(n - 1)
}

//lean:decreases n
func Defer(n int) { defer Defer(n - 1) }

type shape interface{ Area(n int) int }

type square struct{ side int }

//lean:decreases n
func (s square) Area(n int) int { return area(s, n-1) }

//lean:decreases n
func area(s shape, n int) int { return s.Area(n) }

//lean:heap
type node struct {
	next *node
	val  int
}

//lean:decreases n
func Heap(p *node, n int) int { return p.val + Heap(p.next, n-1) }

var count int

//lean:decreases n
func State(n int) { count++; State(n - 1) }

//lean:decreases n
func Input(n int) time.Time { time.Now(); return Input(n - 1) }

type myErr struct{ n int }

//lean:decreases e.n
func (e myErr) Error() string { return myErr{e.n - 1}.Error() }

type box[T any] struct{ v T }

//lean:decreases n
func (b box[T]) Method(n int) int { return b.Method(n - 1) }

type wrapErr struct{ n int }

func (e wrapErr) Error() string { return "e" }

//lean:decreases e.n
func (e wrapErr) Unwrap() error { return wrapErr{e.n - 1}.Unwrap() }

type byDepth []int

func (s byDepth) Len() int           { return len(s) }
func (s byDepth) Less(i, j int) bool { return Depth(s[i]) < Depth(s[j]) }
func (s byDepth) Swap(i, j int)      { s[i], s[j] = s[j], s[i] }

//lean:decreases n
func Depth(n int) int {
	if n <= 0 {
		return 0
	}
	xs := []int{n - 1, n - 2}
	sort.Sort(byDepth(xs))
	return xs[0]
}

// Type parameters that a recursive call does not pass on as they are, and
// one with a union.
//
//lean:decreases n
func Swap[A, B any](a A, b B, n int) int { return Swap(b, a, n-1) }

//lean:decreases n
func Union[T int | string](x T, n int) int { return Union(x, n-1) }
