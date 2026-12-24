// Package trustedkeeplocal has //lean:trusted functions that put the slice x in
// new memory of a local variable (issue #911): it ends with the call, so each
// one is accepted.
package trustedkeeplocal

import "slices"

type T struct {
	X []int
	N int
}

type P struct{ X, Y []int }

//lean:trusted
func Fields(p *P) { p.X, p.Y = p.Y, p.X }

//lean:trusted
func Pointer(q *T, x []int) {
	func(x []int) {
		h := &T{}
		h.X = x
		q.N = len(h.X)
	}(x)
}

//lean:trusted
func Star(q *T, x []int) {
	func(x []int) {
		h := new(T)
		(*h).X = x
		q.N = len(h.X)
	}(x)
}

//lean:trusted
func Struct(q *T, x []int) {
	func(x []int) {
		var h T
		h.X = x
		q.N = len(h.X)
	}(x)
}

//lean:trusted
func Array(q *T, x []int) {
	func(x []int) {
		var h [1]T
		h[0].X = x
		q.N = len(h[0].X)
	}(x)
}

//lean:trusted
func Map(q *T, x []int) {
	func(x []int) {
		h := map[int][]int{}
		h[1] = x
		q.N = len(h[1])
	}(x)
}

//lean:trusted
func Copy(q *T, x []int) {
	func(x []int) {
		h := make([][]int, 1)
		copy(h, [][]int{x})
		copy(h[:1], [][]int{x})
		q.N = len(h[0])
	}(x)
}

//lean:trusted
func Append(q *T, x []int) {
	func(x []int) {
		h := make([][]int, 0, 1)
		h = append(h, x)
		h = append(h[:0], x)
		_ = append([][]int{}, x)
		q.N = len(h)
	}(x)
}

//lean:trusted
func Clone(q *T, x []int) {
	func(x []int) {
		h := slices.Clone(make([][]int, 1))
		h[0] = x
		q.N = len(h)
	}(x)
}

//lean:trusted
func Helped(q *T, x []int) {
	func(x []int) {
		h := &T{}
		reset(h)
		h.X = x
		q.N = size(h)
	}(x)
}

//lean:trusted
func reset(h *T) { func() { h.N = 0 }() }

//lean:trusted
func size(h *T) int { return len(h.X) }

//lean:trusted
func Moves(q *T, a [][]int) {
	func(a [][]int) {
		a[0] = a[0][1:]
		a[0], a[1] = a[1], a[0]
	}(a)
	func() { q.X = q.X[1:] }()
}
