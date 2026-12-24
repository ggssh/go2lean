// Package slicenil compares slices with nil (issue #928).
package slicenil

type Stack []int

func pos(a []int) []int {
	var out []int
	for _, x := range a {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}

//lean:ensures (result == nil) == (len(a) == 0 || a[0] <= 0)
func first(a []int) []int {
	if len(a) == 0 || a[0] <= 0 {
		return nil
	}
	return []int{a[0]}
}

func rec(n int) []int {
	if n <= 0 {
		return nil
	}
	if r := rec(n - 1); r != nil {
		return r
	}
	return []int{n}
}

func C01(a []int) bool { return pos(a) == nil }

func C02(a []int) bool { return first(a) != nil }

func C03(a []int) bool { x := []int{}; return x == nil }

func C04(a []int) bool { x := make([]int, len(a)); return nil == x }

func C05(a []int) bool { var x []int; x = append(x, a...); return x == nil }

func C06(a []int) bool { x := []int{}; x = append(x, a...); return x == nil }

func C07(a []int) bool { x := append([]int(nil), a...); return x != nil }

func C08(a []int) bool { x := make([]int, 3); x = x[:0]; return x == nil }

func C12(a []int) bool { x := pos(a); x = append(x); return x == nil }

func C13(a []int) (r []int) {
	r = pos(a)
	if r == nil {
		return []int{7}
	}
	return
}

func C14(a []int) bool { return C13(a) == nil }

func C19(a []int) bool { x := []int(pos(a)); return Stack(x) == nil }

func two(a []int) ([]int, []int) {
	if len(a) > 0 {
		return nil, []int{}
	}
	return pos(a), make([]int, 0)
}

func C21(a []int) bool { x, y := two(a); return x == nil && y != nil }

func three(a []int) ([]int, []int) { return two(a) }

func C22(a []int) bool { x, y := three(a); return x == nil && y != nil }

func C24(a []int) bool { x := []int{1, 2}; x = x[2:]; return x == nil }

func C25(n int) bool {
	if n > 5 {
		n = 5
	}
	return rec(n) == nil
}

func C26(a []int) bool { x := pos(a); x, y := first(a), 1; return x == nil && y == 1 }

type IDs []int

func mk[T any](n int) []T {
	var out []T
	if n > 0 && n < 9 {
		out = nil
	}
	return out
}
func app[T any](x T, n int) []T {
	var out []T
	for range min(n, 5) {
		out = append(out, x)
	}
	return out
}
func evens(a []int) (r []int) {
	for _, x := range a {
		if x%2 == 0 {
			r = append(r, x)
		}
	}
	return
}
func ev(k int) []int {
	if k <= 0 || k > 20 {
		return nil
	}
	return od(k - 1)
}

func od(k int) []int {
	if k <= 0 || k > 20 {
		return []int{1}
	}
	return ev(k - 1)
}
func empt(k int) []int {
	if k > 0 {
		return []int{}
	}
	return make([]int, 0, 4)
}

func C20(a []int) bool { return evens(a) == nil }

func D22(k int) bool { return ev(k) == nil }

func C23(k int) bool { return od(k) == nil }

func D24(k int) bool { return empt(k) == nil }

func D25(k int) bool { return mk[int](k) == nil }

func D26(k int) bool { return app("a", k) == nil }

func C35(a []int) bool { x := IDs(evens(a)); y := []int(x); return y == nil && x == nil }

func C37(a []int) bool { x := empt(len(a)); x = append(x, evens(a)...); return x == nil }

func C38(a []int) bool { x := evens(a); x = append(x, empt(1)...); return x == nil }

func C42(a []int) bool { x := evens(a); f := func() bool { return x == nil }; return f() }

func C47(a []int) bool {
	switch x := evens(a); {
	case x == nil:
		return true
	}
	return false
}

func C49(a []int) bool {
	x := evens(a)
	{
		x := []int{}
		if x == nil {
			return true
		}
	}
	return x == nil
}

func C52(a []int) int {
	n := 0
	x := evens(a)
	//lean:decreases 5 - n
	for x != nil && n < 5 {
		n++
		if n == 3 {
			x = nil
		}
	}
	return n
}

func C53(a []int) bool { x := make([]int, 0); return x[0:0] == nil }

func C54(a []int) bool { x := []int{5: 1}; return x == nil }

func C55(a []int) bool {
	var x [][]int
	if len(a) > 0 {
		x = append(x, a)
	}
	return x == nil
}

func C63(a []int) (x []int) {
	if len(a) == 1 {
		x = make([]int, 0)
		return
	}
	x = evens(a)
	return x
}

func C65(a []int) ([]int, bool) { r := evens(a); return r, r == nil }
