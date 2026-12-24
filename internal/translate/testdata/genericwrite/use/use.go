// Package use calls methods of generic types that write their
// receiver or an argument (issue #955): the caller sees the writes.
package use

import "genericwrite/dep"

type S[T any] struct {
	v T
	n int
}

func (s *S[T]) Inc() {
	if s != nil {
		s.n++
	}
}

func (s *S[T]) Twice() {
	s.Inc()
	s.Inc()
}

//lean:decreases n
func (s *S[T]) M(n int) {
	if s == nil || n <= 0 {
		return
	}
	s.n++
	s.M(n - 1)
}

type Stack[T any] struct{ items []T }

func (s *Stack[T]) Push(x T) { s.items = append(s.items, x) }

func (s *Stack[T]) Pop() (T, bool) {
	var zero T
	if len(s.items) == 0 {
		return zero, false
	}
	x := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return x, true
}

func (s Stack[T]) CopyTo(dst []T) int { return copy(dst, s.items) }

func (s Stack[T]) Put(m map[string]T, k string, x T) { m[k] = x }

func Inc(a int) int {
	s := &S[string]{n: a % 100}
	s.Inc()
	return s.n
}

func Twice(a int) int {
	s := S[[]int]{n: a % 100}
	s.Twice()
	return s.n
}

func Rec(a int) int {
	s := &S[string]{}
	s.M(a % 8)
	return s.n
}

// Generic is a generic function that calls the method for its own type.
func Generic[T any](x T, n int) int {
	s := &S[T]{v: x, n: n}
	s.Twice()
	return s.n
}

func UseGeneric(a int) int { return Generic("x", a%100) + Generic(a, 3) }

func Push(a, b int) int {
	var s Stack[int]
	s.Push(a)
	s.Push(b)
	return len(s.items)
}

func PushPop(a int, xs []int) (int, int) {
	var s Stack[int]
	for _, x := range xs {
		s.Push(x)
	}
	s.Push(a)
	v, _ := s.Pop()
	w, ok := s.Pop()
	if !ok {
		w = -7
	}
	return v, w + len(s.items)
}

func CopyTo(a int) []int {
	s := Stack[int]{items: []int{a, 2}}
	dst := make([]int, 3)
	s.CopyTo(dst)
	return dst
}

func Put(a int) int {
	m := map[string]int{}
	Stack[int]{}.Put(m, "k", a)
	return len(m)*10 + m["k"]%10
}

func DepPush(a int) int {
	var s dep.Stack[int]
	s.Push(a)
	s.Push(a)
	return len(s.Items)
}

func DepSet(k string, a int) (string, int, int) {
	p := &dep.Pair[string, int]{}
	p.Set("x", 1)
	p.Set(k, a)
	return p.K, p.V, p.N
}

func DepInto(a int) []int {
	xs := []int{0, 0}
	dep.Pair[string, int]{V: a}.Into(xs)
	return xs
}
