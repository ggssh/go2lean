// Package heapnodes is the recipe for a graph of nodes (claim #987): with
// lean:heap on the node, a map can hold its pointers, and a copy of a pointer
// and the value of a range loop can be written through.
package heapnodes

//lean:heap
type node struct {
	name, phase string
	gen         int
}

func (n *node) start() { n.gen++; n.phase = "running" }

type graph struct {
	nodes    map[string]*node
	children map[string][]string
}

func (g *graph) startAll() {
	//lean:invariant true
	for _, n := range g.nodes {
		n.phase = "pending"
		n.start()
	}
}

func Range() int {
	a, b := &node{name: "a"}, &node{name: "b", gen: 3}
	g := &graph{nodes: map[string]*node{"a": a, "b": b}, children: map[string][]string{}}
	g.children["a"] = append(g.children["a"], "b")
	g.startAll()
	return a.gen*100 + b.gen*10 + len(g.children["a"])
}

// Same has one node two times in the slice.
func Same() int {
	a := &node{}
	//lean:invariant true
	for _, n := range []*node{a, a} {
		n.gen++
	}
	return a.gen
}

func Copy() int {
	g := &graph{nodes: map[string]*node{"a": &node{gen: 1}}}
	n := g.nodes["a"]
	m := n
	m.start()
	n.gen += 10
	return g.nodes["a"].gen
}

// Missing panics: the node is nil.
func Missing() int {
	g := &graph{nodes: map[string]*node{}}
	n := g.nodes["z"]
	n.gen = 1
	return n.gen
}
