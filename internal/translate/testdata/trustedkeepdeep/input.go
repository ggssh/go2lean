// Package trustedkeepdeep has //lean:trusted functions that keep the slice x in
// the parameter q through local variables (issue #911): the local variable is
// new, but a pointer in it is the one of the parameter. Each one is an error
// with the reason that the function keeps x in q.
package trustedkeepdeep

import (
	"reflect"
	"slices"
	"sort"
)

type T struct {
	X []int
	N int
}

type H struct{ t *T }

//lean:trusted
func MapLocal(q *T, x []int) {
	func(q *T, x []int) {
		m := map[int]*T{}
		m[0] = q
		m[0].X = x
	}(q, x)
}

//lean:trusted
func SliceLocal(q *T, x []int) {
	func(q *T, x []int) {
		m := make([]*T, 1)
		m[0] = q
		m[0].X = x
	}(q, x)
}

//lean:trusted
func PointerLocal(q *T, x []int) {
	func(q *T, x []int) {
		h := &H{}
		h.t = q
		h.t.X = x
	}(q, x)
}

//lean:trusted
func StarLocal(q *T, x []int) {
	func(q *T, x []int) {
		h := new(*T)
		*h = q
		(*h).X = x
	}(q, x)
}

//lean:trusted
func Literal(q *T, x []int) {
	func(q *T, x []int) {
		h := H{q}
		h.t.X = x
	}(q, x)
}

//lean:trusted
func Declared(q *T, x []int) {
	func(q *T, x []int) {
		var h = q
		h.X = x
	}(q, x)
}

//lean:trusted
func Ranged(q *T, x []int) {
	func(q *T, x []int) {
		for _, h := range []*T{q} {
			h.X = x
		}
	}(q, x)
}

//lean:trusted
func Switched(q *T, x []int) {
	func(q any, x []int) {
		switch h := q.(type) {
		case *T:
			h.X = x
		}
	}(q, x)
}

//lean:trusted
func Filled(q *T, x []int) {
	func(q *T, x []int) {
		var h H
		fill(&h, q)
		h.t.X = x
	}(q, x)
}

//lean:trusted
func fill(h *H, q *T) { func() { h.t = q }() }

//lean:trusted
func (h *H) fill(q *T) { fill(h, q) }

//lean:trusted
func FilledMethod(q *T, x []int) {
	func(q *T, x []int) {
		var h H
		h.fill(q)
		h.t.X = x
	}(q, x)
}

//lean:trusted
func Reflected(q *T, x []int) {
	func(q *T, x []int) {
		var h *T
		reflect.ValueOf(&h).Elem().Set(reflect.ValueOf(q))
		h.X = x
	}(q, x)
}

//lean:trusted
func Appended(q *T, x []int) {
	func(q *T, x []int) {
		var hs []*T
		hs = append(hs, q)
		hs[0].X = x
	}(q, x)
}

//lean:trusted
func Copied(q *T, x []int) {
	func(q *T, x []int) {
		hs := make([]*T, 1)
		copy(hs, []*T{q})
		hs[0].X = x
	}(q, x)
}

//lean:trusted
func Cloned(q *T, x []int) {
	func(q *T, x []int) {
		hs := slices.Clone([]*T{q})
		hs[0].X = x
	}(q, x)
}

//lean:trusted
func Called(q *T, x []int) {
	func(q *T, x []int) {
		func() *T { return q }().X = x
	}(q, x)
}

//lean:trusted
func Sorted(q *T, x []int) {
	func(q *T, x []int) {
		sort.Slice([]int{1, 2}, func(i, j int) bool { q.X = x; return false })
	}(q, x)
}

//lean:trusted
func Append2(q *[][]int, x []int) {
	func(q *[][]int, x []int) { _ = append((*q)[:0], x) }(q, x)
}

// Double puts each pointer in two elements.
//
//lean:trusted
func Double(q *[][]int) { func() { *q = append(*q, *q...) }() }

type Node struct{ Left, Right *Node }

//lean:trusted
func Twice(q *Node) { func() { q.Left = &Node{Left: q.Left, Right: q.Left} }() }

// Delete keeps nothing: its only error is the one for the slice expression.
//
//lean:trusted
func Delete(q *T) { func() { q.X = append(q.X[:1], q.X[2:]...) }() }

//lean:trusted
func Swapped(q *T, x []int) {
	func(q *T, x []int) {
		b := T{X: x}
		b.X, q.X = q.X, b.X
	}(q, x)
}
