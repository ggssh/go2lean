// Package baseonce has statements that read and write a place in the result of
// a call: Go calls the function once (issue #1025).
package baseonce

//lean:heap
type node struct {
	v    int
	next *node
	s    []int
	m    map[string]int
}

func (n *node) adv() *node { n.v += 10; return n.next }

func me(n *node) *node { n.v++; return n }

func Next() int {
	n := &node{next: &node{v: 1}}
	n.adv().v++
	n.adv().v += 3
	x := 7 - n.next.v
	n.adv().v = x
	return n.v*10 + n.next.v
}

func Map() (int, int, int) {
	n := &node{m: map[string]int{"a": 1, "b": 2}}
	n = me(n)
	me(n).m["b"]++
	delete(me(n).m, "a")
	return n.m["b"], len(n.m), n.v
}

func Element() (int, int) {
	n := &node{s: []int{1, 2, 3}}
	i := n.v + 1
	me(n).s[i]++
	return n.s[1], n.v
}

func Entry() (int, int) {
	ns := map[string][]*node{"a": {&node{m: map[string]int{"x": 1}}}}
	me(ns["a"][0]).m["x"]++
	me(ns["a"][0]).v *= 3
	return ns["a"][0].v, ns["a"][0].m["x"]
}
