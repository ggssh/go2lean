// Package indexonce has statements that read and write one place with an
// index that calls a function which changes the program: Go calls it once,
// before the value on the right (issue #1012).
package indexonce

import "strings"

var calls int

func next() int { calls++; return calls - 1 }

func key() string { calls++; return "a" }

func parity(x int) int { return x % 2 }

type box struct {
	in map[string]int
	b  strings.Builder
}

func Inc() (int, int, int) {
	calls = 0
	s := []int{1, 2, 3, 4}
	s[next()]++
	s[next()] -= 5
	return calls, s[0], s[1]
}

func Rows() (int, int, int) {
	calls = 0
	s := [][]int{{1, 2, 3}, {4, 5, 6}}
	s[next()][next()] += next()
	return calls, s[0][1], s[1][1]
}

func Entries() (int, int, int) {
	calls = 0
	m := map[string]map[string]int{"a": {"x": 1, "y": 2}}
	m[key()]["x"]++
	delete(m[key()], "y")
	n := map[string][]int{"a": {1}}
	n[key()][0] += 4
	return calls, m["a"]["x"]*10 + len(m["a"]), n["a"][0]
}

func Fields() (int, int) {
	calls = 0
	s := []box{{in: map[string]int{"x": 1, "y": 2}}, {in: map[string]int{"x": 5}}}
	delete(s[next()].in, "x")
	return calls, len(s[0].in)*10 + len(s[1].in)
}

func Build() (int, int) {
	calls = 0
	s := make([]box, 2)
	s[next()].b.WriteString("abc")
	return calls, s[0].b.Len()
}

// Order: Go calls the function of the target before the one of the value.
func Order() (int, int) {
	calls = 0
	s := []int{7, 8, 9}
	s[next()] = next() + 10
	return s[0], s[1]
}

func current() int { return calls }

// Target reads calls before the value changes it.
func Target() (int, int) {
	calls = 0
	s := []int{7, 8, 9}
	s[current()] = next() + 10
	return s[0], s[1]
}

// Value reads calls after the target changes it.
func Value() (int, int) {
	calls = 0
	s := []int{7, 8, 9}
	s[next()] = current() + 10
	return s[0], s[1]
}

func table() map[int]int { calls++; return map[int]int{0: 7, 1: 8} }

// Has reads a map with two results.
func Has() (int, int, int) {
	calls = 0
	m := map[int]int{0: 4, 1: 5}
	v, ok := m[next()]
	if ok {
		v += 10
	}
	w, ok := table()[next()]
	if !ok {
		w = 1
	}
	return calls, v, w
}

type point struct{ n int }

func Star() (int, int, int) {
	calls = 0
	s := []*point{}
	a := &point{n: 1}
	s = append(s, a)
	b := &point{n: 2}
	s = append(s, b)
	(*s[next()]).n++
	return calls, s[0].n, s[1].n
}

func Two() (int, int, int) {
	calls = 0
	s := []int{7, 8, 9}
	s[next()], s[next()] = 5, next()
	return calls, s[0], s[1]
}

// Same calls a function that changes nothing two times.
func Same(x int) (int, int) {
	s := [][]int{{1}, {2}, {3}}
	i := x & 7
	s[parity(i)] = append(s[parity(i)], x)
	return len(s[0]), len(s[1])
}

// Through assigns an element and then its slice, and two places that are
// not in one another.
func Through() (int, int, int) {
	s := [][]int{{1, 2}, {3}}
	s[0][0], s[0] = 5, []int{8, 9}
	s[0][1], s[1][0] = s[1][0], s[0][1]
	a := [2][2]int{{1, 2}, {3, 4}}
	a[0], a[0][1] = [2]int{5, 6}, 7
	return s[0][0]*10 + s[0][1], s[1][0], a[0][0]*10 + a[0][1]
}
