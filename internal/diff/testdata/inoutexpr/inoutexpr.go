// Package inoutexpr calls functions that write an argument in an expression: the
// results are the ones of Go.
package inoutexpr

type Stack struct{ items []int }

func (s *Stack) Push(x int) int {
	s.items = append(s.items, x)
	return len(s.items)
}

func (s *Stack) Pop() int {
	if len(s.items) == 0 {
		return -1
	}
	x := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return x
}

func set(xs []int, v int) int {
	if len(xs) == 0 {
		return 0
	}
	xs[0] = v
	return v * 2
}

func double(x int) int { return x * 2 }

// Set reads the slice after the write.
func Set(xs []int, k int) int {
	if set(xs, k)+1 > 9 {
		return xs[0]
	}
	return k
}

func If(a, b int) (int, int) {
	s := Stack{}
	if s.Push(a) > 1 {
		return -1, 0
	}
	if s.Push(b)+1 > 9 {
		return -2, 0
	} else if s.Pop() > 3 {
		return 1, len(s.items)
	}
	return 2, len(s.items)
}

func Statements(xs []int, k int) (int, int, int) {
	n := len(xs)
	a := 1 + set(xs, k)
	n += set(xs, a)
	var b = double(set(xs, n+k))
	c, d := set(xs, b), k
	switch set(xs, c+1) % 3 {
	case 0:
		d++
	case 1:
		d--
	}
	return a + n, b*c - d, set(xs, k) + 1
}

// Order has the call after the arguments of the outer one, and before it.
func Order(k int) int {
	s := Stack{}
	double(s.Push(k))
	x := double(double(s.Push(k + 1)))
	return x*100 + s.Pop()
}

// Closure calls a literal that changes x.
func Closure(k int) (int, int) {
	x := k
	inc := func(d int) int {
		x += d
		return x * 2
	}
	y := 1 + inc(2)
	if inc(y) > 9 {
		y = 0
	}
	return x, y
}
