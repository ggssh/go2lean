// Package genericwrite has calls of methods of a generic type that write
// their receiver or a slice: the caller gets the write back, as for a method
// of another type (found with issue #913: the call lost the write).
package genericwrite

type stack[T any] struct {
	items []T
	n     int
}

func (s *stack[T]) push(v T) {
	s.items = append(s.items, v)
	s.n++
}

func (s *stack[T]) pushTwice(v T) {
	s.push(v)
	s.push(v)
}

func (s *stack[T]) pop() T {
	v := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return v
}

func (s stack[T]) copyTo(dst []T) {
	dst[0] = s.items[0]
}

// Len gives 1.
//
//lean:ensures result == 1
func Len() int {
	s := stack[int]{}
	s.push(3)
	return len(s.items)
}

// Two has a pointer, and a generic method that calls another one.
//
//lean:ensures true
func Two() int {
	s := &stack[int]{}
	s.pushTwice(3)
	s.items[0] = 5
	v := s.pop()
	return v*10 + s.n
}

// Into writes a slice.
//
//lean:ensures true
func Into() int {
	s := stack[int]{items: []int{5}}
	d := []int{1}
	s.copyTo(d)
	return d[0]
}

type counter[T any] struct {
	v T
	n int
}

func (c *counter[T]) inc() {
	if c != nil {
		c.n++
	}
}

func (c *counter[T]) twice() {
	c.inc()
	c.inc()
}

// Counter is the program of issue #955: Go returns 3.
func Counter() int {
	c := &counter[string]{}
	c.inc()
	c.twice()
	return c.n
}
