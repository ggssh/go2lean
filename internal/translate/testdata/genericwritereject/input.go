package genericwritereject

type S[T any] struct{ v T }

// Add is an append function: its result can have the memory of xs.
func (s S[T]) Add(xs []T, x T) []T { return append(xs, x) }

// In Go ys and zs have the same memory: the result is 4 (issue #955).
//
//lean:ensures true
func Shared(a int) int {
	xs := make([]int, 1, 4)
	ys := S[int]{}.Add(xs, 1)
	zs := S[int]{}.Add(xs, 2)
	return ys[1] + zs[1]
}

func (s *S[T]) Set(v T) { s.v = v }

type Setter interface{ Set(v int) }

type I struct{ S[int] }

// A method that writes its receiver, as a value.
//
//lean:ensures true
func Value(a int) int {
	s := S[int]{}
	f := s.Set
	f(a)
	return s.v
}

// The append writes arr[1]: in Go the result is 77.
//
//lean:ensures true
func Array(x int) int {
	arr := [4]int{1, 2, 3, 4}
	h := arr[:1]
	h = S[int]{}.Add(h, 77)
	return arr[1]
}
