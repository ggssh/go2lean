// Package targetorder has calls in the target of an assignment (issue #1029), and
// v, ok = m[f()]. next gives another value each time, so a result has the order and
// the number of the calls.
package targetorder

import (
	"os"
	"strings"
)

var g int

//lean:may_panic
func next() int { g++; return g }

//lean:may_panic
func ex(k int) int {
	if k > 5 {
		os.Exit(3)
	}
	return 1
}

//lean:may_panic
func boom(k int) int {
	if k > 3 {
		panic("boom")
	}
	return 1
}

type T struct {
	n  int
	xs []int
}

//lean:may_panic
func Slice() (int, int) { g = 0; a := make([]int, 4); a[next()] = next() * 10; return a[1], a[2] }

//lean:may_panic
func Map() (int, int) { g = 0; a := map[int]int{}; a[next()] = next() * 10; return a[1], a[2] }

//lean:may_panic
func Op() (int, int) { g = 0; a := make([]int, 4); a[next()] += next() * 10; return a[1], a[2] }

//lean:may_panic
func OpMap() (int, int) { g = 0; a := map[int]int{}; a[next()] += next() * 10; return a[1], a[2] }

//lean:may_panic
func Inc() (int, int, int) { g = 0; a := make([]int, 4); a[next()]++; return a[1], a[2], g }

//lean:may_panic
func Tuple() (int, int, int, int) {
	g = 0
	a := make([]int, 6)
	a[next()], a[next()] = next()*10, next()*100
	return a[1], a[2], a[3], a[4]
}

//lean:may_panic
func two() (int, int) { g++; return g, g * 7 }

//lean:may_panic
func Two() (int, int, int, int) {
	g = 0
	a := make([]int, 6)
	a[next()], a[next()] = two()
	return a[1], a[2], a[3], a[4]
}

//lean:may_panic
func CommaOk() (int, int, bool) {
	g = 0
	a := make([]int, 6)
	m := map[int]int{2: 5}
	ok := false
	a[next()], ok = m[next()]
	return a[1], a[2], ok
}

//lean:may_panic
func Nested() (int, int, int) {
	g = 0
	a := [][]int{{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}}
	a[next()][next()] = next()
	return a[1][2], a[2][1], g
}

//lean:may_panic
func Exit(k int) int { a := make([]int, 4); a[ex(k)] = boom(k); return a[1] }

//lean:may_panic
func DivExit(k, z int) int { a := make([]int, 4); a[1/z] = ex(k); return a[1] }

//lean:may_panic
func OpDiv(k, z int) int { x := 7; x /= z * ex(k); return x }

//lean:may_panic
func Part() (int, int, int) {
	g = 0
	a := make([]int, 6)
	b := a[1:]
	b[next()] = next()
	return a[2], a[3], g
}

//lean:may_panic
func Field() (int, int) { g = 0; a := make([]T, 4); a[next()].n = next(); return a[1].n, a[2].n }

//lean:may_panic
func Delete() (int, int) { g = 0; a := map[int]int{1: 1, 2: 1}; delete(a, next()); return len(a), g }

//lean:may_panic
func Str() string { g = 0; a := make([]string, 4); a[next()] += "x"; return a[1] + "|" + a[2] }

//lean:may_panic
func If() (int, int, int) {
	g = 0
	a := make([]int, 4)
	if a[next()] = next(); a[1] > 0 {
		return a[1], a[2], 1
	}
	return a[1], a[2], 0
}

//lean:may_panic
func AppendStr() (int, int, int) {
	g = 0
	a := map[int]string{1: "a", 2: "b"}
	a[next()] = a[next()] + "x"
	return len(a[1]), len(a[2]), g
}

type U struct{ xs []int }

//lean:may_panic
func Conv() (int, int) {
	g = 0
	a := make([]int, 4)
	a[int(int8(next()))] = int(int8(next()))
	return a[1], a[2]
}

//lean:may_panic
func Args(k int) (int, int) {
	g = 0
	a := make([]int, 40)
	a[ex(next())] = ex(k) + next()
	return a[1], a[2]
}

//lean:may_panic
func Arr(k int) (int, int) { g = 0; var a [4]int; a[next()] = next(); return a[1], a[2] }

//lean:may_panic
func NilMap(k int) int { var m map[int]int; m[k] = ex(k); return 1 }

//lean:may_panic
func Range(k int) int { a := make([]int, 2); a[k] = ex(k + 4); return 1 }

//lean:may_panic
func Tuple2(k, z int) (int, int) {
	a := make([]int, 4)
	b := 0
	a[ex(z)], b = boom(k), ex(k)
	return a[1], b
}

//lean:may_panic
func Post(n int) (int, int, int, int) {
	g = 0
	a := make([]int, 40)
	//lean:decreases 9 - i
	for i := 0; i < 3; a[next()]++ {
		i++
		a[0] += i
	}
	return a[1], a[2], a[3], a[0]
}

//lean:may_panic
func Build() (string, string, int) {
	g = 0
	a := make([]strings.Builder, 4)
	a[next()].WriteString("x")
	return a[1].String(), a[2].String(), g
}

//lean:may_panic
func BuildN() (string, int, int, int) {
	g = 0
	a := make([]strings.Builder, 4)
	b := make([]int, 5)
	b[next()], _ = a[next()].WriteString("x")
	return a[2].String(), b[1], b[2], g
}

//lean:may_panic
func DelNested() (int, int, int) {
	g = 0
	a := [3]map[int]int{{1: 1, 2: 2}, {1: 1, 2: 2}, {1: 1, 2: 2}}
	delete(a[next()], next())
	return len(a[1]), len(a[2]), g
}

type N struct{ m map[int]int }

//lean:may_panic
func DelMap() (int, int, int) {
	g = 0
	a := map[int]N{1: {map[int]int{2: 2}}, 2: {map[int]int{2: 2}}}
	delete(a[next()].m, next())
	return len(a[1].m), len(a[2].m), g
}

//lean:may_panic
func Assert(v any) (int, int, bool) {
	g = 0
	a := make([]int, 5)
	ok := false
	a[next()], ok = v.(int)
	return a[1], a[2], ok
}

func key(i int) int { return i & 3 }

// The function has no state, so key gives the same value again.
//
//lean:may_panic
func Pure(i int) (int, int) {
	a := make([]U, 4)
	a[key(i)].xs = append(a[key(i)].xs, i)
	return len(a[0].xs), len(a[1].xs)
}

//lean:may_panic
func pair(xs []int) (int, int) {
	if len(xs) > 0 {
		xs[0]++
	}
	return 5, 6
}

//lean:may_panic
func PairOk(k int) (int, int, bool) {
	a := make([]int, 9)
	m := map[int]int{1: 3}
	ok := false
	a[ex(k)+1], ok = m[ex(k)]
	return a[1], a[2], ok
}

//lean:may_panic
func Mul(k int) (int, int) {
	g = 0
	a := map[string]int{"a": 2}
	b := map[int]string{1: "a", 2: "b"}
	a[b[next()]] *= next() + k
	return a["a"], a["b"]
}

//lean:may_panic
func Min() (int, int) { g = 0; a := make([]int, 5); a[min(next(), 3)] = next(); return a[1], a[2] }

//lean:may_panic
func Lib() (int, int) {
	a := make([]int, 5)
	a[strings.Index("abc", "b")] += strings.Index("abc", "c")
	return a[1], a[2]
}

//lean:may_panic
func WholeArr() (int, int) {
	g = 0
	a := [3]int{}
	b := [3][3]int{}
	b[next()][0] = 7
	a[next()] = b[1][next()-3]
	return a[2], g
}

//lean:may_panic
func mp() map[int]int { g++; return map[int]int{g: g * 10} }

//lean:may_panic
func Ok() (int, bool, int) { g = 0; m := map[int]int{1: 3}; v, ok := m[next()]; return v, ok, g }

//lean:may_panic
func OkMap() (int, bool, int) { g = 0; v, ok := mp()[next()-1]; return v, ok, g }

//lean:may_panic
func IfOk() (int, int) {
	g = 0
	m := map[int]int{1: 3}
	if v, ok := m[next()]; ok {
		return v, g
	}
	return -1, g
}

//lean:may_panic
func IfSet() (int, int) {
	g = 0
	m := map[int]bool{1: true}
	if _, ok := m[next()]; ok {
		return 1, g
	}
	return -1, g
}
