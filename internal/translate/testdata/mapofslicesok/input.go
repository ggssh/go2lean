// Package mapofslicesok has maps of slices and maps of maps (claim #987),
// with one name for each slice and each map.
package mapofslicesok

import (
	"maps"
	"slices"
)

// DAG has the maps of a graph: the names of the children of each node.
type DAG[N any] struct {
	nodes    map[string]N
	children map[string][]string
	parents  map[string][]string
}

func New[N any]() DAG[N] {
	return DAG[N]{nodes: make(map[string]N), children: make(map[string][]string), parents: make(map[string][]string)}
}

func (d *DAG[N]) AddEdge(from, to string) {
	d.children[from] = append(d.children[from], to)
	d.parents[to] = append(d.parents[to], from)
}

func Edges() int {
	d := New[int]()
	d.AddEdge("a", "b")
	d.AddEdge("a", "c")
	d.AddEdge("b", "c")
	return len(d.children)*1000 + len(d.children["a"])*100 + len(d.parents["c"])*10 + len(d.parents["z"])
}

func Write() int {
	m := map[string][]int{"a": {1, 2}, "b": {3}}
	m["a"][0] = 7
	m["b"][0]++
	m["c"] = append(m["c"], 5)
	delete(m, "z")
	return m["a"][0]*100 + m["b"][0]*10 + m["c"][0] + len(m)
}

// Missing panics: the entry is nil.
func Missing() int {
	m := map[string][]int{"a": {1}}
	m["z"][0] = 1
	return len(m)
}

func Sum(m map[string][]int) int {
	n := 0
	//lean:invariant true
	for _, v := range m {
		//lean:invariant true
		for _, x := range v {
			n += x
		}
	}
	return n
}

func Copy(m map[string][]int) map[string][]int {
	out := make(map[string][]int, len(m))
	//lean:invariant true
	for k, v := range m {
		out[k] = slices.Clone(v)
	}
	return out
}

func UseCopy() int {
	m := map[string][]int{"a": {1, 2}}
	n := Copy(m)
	n["a"][0] = 9
	return m["a"][0]*10 + n["a"][0]
}

func Read() int {
	m := map[string][]int{"a": {1, 2}, "b": {3}}
	x, y := m["a"], m["b"]
	return x[1]*10 + y[0]
}

type gens map[string]map[string]int

// fresh and record keep, for each task, the last number of each parent.
func (g gens) fresh(task string, parents map[string]int) bool {
	seen, ok := g[task]
	if !ok {
		return true
	}
	//lean:invariant true
	for p, n := range parents {
		if n > seen[p] {
			return true
		}
	}
	return false
}

func (g gens) record(task string, parents map[string]int) { g[task] = maps.Clone(parents) }

func Record() bool {
	g := gens{}
	p := map[string]int{"x": 1}
	g.record("t", p)
	p["x"] = 2
	return g.fresh("t", p) && !g.fresh("t", map[string]int{"x": 1}) && g.fresh("u", p)
}

func Nested() int {
	m := map[string]map[string]int{"a": {"x": 1, "y": 2}}
	if m["b"] == nil {
		m["b"] = map[string]int{}
	}
	m["b"]["z"]++
	m["a"]["x"] += 4
	delete(m["a"], "y")
	delete(m["q"], "y")
	return len(m)*1000 + len(m["a"])*100 + m["a"]["x"]*10 + m["b"]["z"]
}

func SwapInts() int {
	m := map[string]int{"a": 1, "b": 2}
	m["a"], m["b"] = m["b"], m["a"]
	return m["a"]*10 + m["b"]
}
