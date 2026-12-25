// Package inoutexpr calls functions that write an argument in an expression: the
// model makes the call before the statement (Kit internal/task_node.go,
// internal/terminal.go).
package inoutexpr

import "sync"

type Stack struct{ items []int }

//lean:requires s != nil && len(s.items) < 1000
//lean:ensures s != nil && len(s.items) == len(old(s.items)) + 1
func (s *Stack) Push(x int) int {
	s.items = append(s.items, x)
	return len(s.items)
}

//lean:requires s != nil
//lean:ensures s != nil && len(s.items) <= len(old(s.items))
func (s *Stack) Pop() int {
	if len(s.items) == 0 {
		return -1
	}
	x := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return x
}

//lean:ensures len(xs) == len(old(xs)) && (len(xs) > 0 ==> xs[0] == v)
func set(xs []int, v int) int {
	if len(xs) == 0 {
		return 0
	}
	xs[0] = v
	return v * 2
}

func double(x int) int { return x * 2 }

type Node struct {
	mu    sync.RWMutex
	Phase string
	gen   int
	Kind  string
}

//lean:requires n != nil
//lean:ensures n != nil && result == n.Phase
func (n *Node) getPhase() string {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.Phase
}

//lean:requires n != nil
//lean:ensures n != nil
func (n *Node) getGen() int {
	n.mu.RLock()
	defer n.mu.RUnlock()
	g := n.gen
	g++
	return g
}

func (n Node) kind() string { return n.Kind }

//lean:ensures phase == "waiting" ==> result
func blocked(phase string, job bool) bool { return phase == "waiting" || job && phase != "succeeded" }

// Blocked is Kit's TaskNode.blocked.
//
//lean:requires n != nil
//lean:ensures n.Phase == "waiting" ==> result
func (n *Node) Blocked() bool {
	return blocked(n.getPhase(), n.Kind == "job")
}

// Two locks the mutex two times in one statement.
//
//lean:requires n != nil
//lean:ensures true
func (n *Node) Two() int {
	return n.getGen() + n.getGen() + len(n.Phase)
}

// Set reads the slice after the write.
//
//lean:requires len(xs) > 0
//lean:ensures result == k
func Set(xs []int, k int) int {
	if set(xs, k)+1 > 9 {
		return xs[0]
	}
	return k
}

// Count is Kit's workflowTitle.
func Count(nodes []*Node) (int, int) {
	running, failed := 0, 0
	for i := range nodes {
		node := nodes[i]
		if node == nil {
			continue
		}
		switch node.getPhase() {
		case "failed":
			failed++
		case "running", "stalled":
			running++
		}
	}
	return running, failed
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
