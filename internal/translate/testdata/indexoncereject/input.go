// Package indexoncereject has assignments that Go does in an order that the
// model does not have (issue #1012).
package indexoncereject

import "time"

var calls int

func next() int { calls++; return calls - 1 }

type box struct {
	s []int
	m map[string]int
}

// Append reads the element 1 and writes the element 0.
func Append() int {
	calls = 0
	s := [][]int{{3, 1}, {2, 1}}
	s[next()] = append(s[next()], 5)
	return len(s[0])
}

func AppendAll(b []int) int {
	calls = 0
	m := map[int][]int{0: {3, 1}, 1: {2, 1}}
	m[next()] = append(m[next()], b...)
	return len(m[0])
}

// Row writes 5 to the old row.
func Row() int {
	s := [][]int{{1, 2}, {3}}
	s[0], s[0][0] = []int{8, 9}, 5
	return s[0][0]
}

func Field() int {
	b := box{s: []int{1}}
	b.s, b.s[0] = []int{3, 4}, 5
	return b.s[0]
}

func Map() int {
	b := box{m: map[string]int{}}
	b.m, b.m["x"] = map[string]int{}, 5
	return len(b.m)
}

func Entry() int {
	m := map[string][]int{"a": {7}}
	m["a"], m["a"][0] = []int{1, 2}, 5
	return m["a"][0]
}

func two() ([]int, int) { return []int{1, 2}, 5 }

func Results() int {
	m := map[string][]int{"a": {7}}
	m["a"], m["a"][0] = two()
	return m["a"][0]
}

// Inside: the target before can hold the slice that the second goes
// through.
func Inside() int {
	u := []box{{s: []int{1}}, {s: []int{2}}}
	u[0], u[0].s[0] = box{s: []int{7}}, 5
	return u[0].s[0]
}

func Pointer(p *[][]int) {
	(*p)[0], (*p)[0][0] = []int{7}, 9
}

type node struct {
	v    int
	next *node
}

func Next() int {
	n := &node{v: 1, next: &node{v: 2}}
	n.next, n.next.v = &node{v: 3}, 5
	return n.next.v
}

func pick() int { return int(time.Now().Unix() & 1) }

// Input can read one element and write the other.
func Input() int {
	s := [][]int{{1, 2}, {3}}
	s[pick()] = append(s[pick()], next())
	return len(s[0])
}

func InputMap() int {
	m := map[int][]int{0: {1}, 1: {2, 3}}
	m[pick()] = append(m[pick()], 5)
	return len(m[0])
}

func InputDirect() int {
	s := [][]int{{1, 2}, {3}}
	s[time.Now().Unix()&1] = append(s[time.Now().Unix()&1], 5)
	return len(s[0])
}

// Cut gives the element 0 the memory of the element 1.
func Cut() int {
	calls = 0
	m := map[int][]int{0: {1, 2}, 1: {3, 4}}
	m[next()] = append(m[next()][:0], 7)
	return m[1][0]
}

func CutRow() int {
	calls = 0
	s := [][]int{{1, 2}, {3, 4}}
	s[next()] = append(s[next()][:1], 7)
	return s[1][1]
}

func CutField() int {
	calls = 0
	m := map[int][]box{0: {{s: []int{1}}}, 1: {{s: []int{2}}}}
	m[next()][0].s = append(m[next()][0].s[:0], 7)
	return m[1][0].s[0]
}

func grown(s []int) []int { return append(s, 1) }

func Call() int {
	calls = 0
	s := [][]int{{1, 2}, {3, 4}}
	s[next()] = grown(s[next()])
	return s[1][0]
}

// Swap has four elements.
func Swap() int {
	calls = 0
	s := [][]int{{1}, {2}, {3}, {4}}
	s[next()], s[next()] = s[next()], s[next()]
	s[0][0] = 9
	return s[2][0]
}

func nodes() []*node {
	calls = 0
	s := []*node{}
	a := &node{v: 1, next: &node{v: 3}}
	s = append(s, a)
	b := &node{v: 2, next: &node{v: 4}}
	s = append(s, b)
	return s
}

// Outer gives the node of the element 1 a second name.
func Outer() int {
	s := nodes()
	s[next()] = &node{next: s[next()]}
	return s[0].next.v
}

func OuterWrite() int {
	s := nodes()
	s[next()] = &node{next: s[next()]}
	s[1].v = 9
	return s[0].next.v
}

func Follow() int {
	s := nodes()
	s[next()] = s[next()].next
	return s[0].v
}
