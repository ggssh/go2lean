// Package slicenil compares slices with nil where the code shows which of the
// two empty slices of Go a slice can be (issue #928).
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

func Converted() bool {
	x := []string(nil)
	return x == nil
}

// inLit has a return of a function literal, which is not one of its own.
func inLit(a []int) []int {
	f := func() []int { return []int{} }
	if len(f()) == len(a) {
		return nil
	}
	return []int{1}
}

func InLit(a []int) bool { return inLit(a) == nil }

// MakeEmpty is false in Go: make gives a slice that is not nil.
func MakeEmpty() bool { x := make([]int, 0); return x == nil }

// ConvertNil is true in Go.
func ConvertNil() bool { x := []int(nil); return x == nil }
