// Package defernested has defer statements in nested blocks, and random programs (issue #928).
package defernested

import "sync"

var mu sync.Mutex

func must(x int) {
	if x < 0 {
		panic("neg")
	}
}

type R struct{ n int }

func (r R) Check() { must(r.n) }

func If(a int) int {
	if a > 0 {
		defer must(a - 5)
	}
	return a
}

func Order(a, b int) (int, int) {
	x := a
	if a > b {
		defer must(x)
		x = -1
		if b > 3 {
			defer must(b - 4)
			return x, 1
		}
	} else {
		x = 7
		defer must(b)
		if a == 0 {
			return x, 2
		}
	}
	x++
	defer must(x + 100)
	return x, 3
}

func Switch(xs []int) int {
	s := 0
	switch len(xs) {
	case 0:
		return 0
	case 1:
		defer must(xs[0])
	default:
		{
			r := R{xs[1]}
			defer r.Check()
			r = R{-1}
			s = r.n
		}
	}
	for _, x := range xs {
		if x == 3 {
			return x
		}
		s += x
	}
	return s
}

func Named(a int) (r int) {
	r = 1
	if a > 1 {
		defer must(r - a)
		r = 2
		return
	}
	r = 3
	return
}

func Lock(a int) int {
	if a > 1 {
		mu.Lock()
		defer mu.Unlock()
	}
	return a
}

func Fail(a, b int) (int, error) {
	if a > 1 {
		if b > 1 {
			defer must(a - b)
		}
		return Named(b), nil
	}
	if b == 0 {
		panic("x")
	}
	return a / b, nil
}

func ElseIf(a int) int {
	if x := a * 2; x > 4 {
		defer must(x - 8)
	} else if x > 0 {
		defer must(x - 3)
	}
	return a
}

func NoResult(a int) {
	if a > 0 {
		defer must(a - 3)
	}
}

func sum(limit uint8, e any, xs ...int) {
	n := 0
	for _, x := range xs {
		n += x
	}
	if n > int(limit) || e == nil && len(xs) == 2 {
		panic("sum")
	}
}

// Packed passes its arguments as the slice of a ... parameter, and values that
// take the type of the parameter.
func Packed(a, b int) int {
	x := a % 100
	defer sum(90, a, x, 3)
	if b > 0 {
		defer sum(200, nil, x, 1, 100)
		if b > 50 {
			defer sum(9, nil, 1, 2)
		}
	}
	x = 1000
	return x
}

// Spread passes a slice as the ... parameter.
func Spread(xs []int) int {
	defer sum(5, nil, xs...)
	defer sum(0, nil)
	return len(xs)
}
