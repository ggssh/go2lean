// Package deferheap has deferred calls that read the nodes of a marked type:
// the call reads the heap at the return, as in Go, so a write after the defer
// is no error (issue #971).
package deferheap

// Node is a node of a list.
//
//lean:heap
type Node struct {
	Val  int
	Next *Node
}

func (n *Node) check() {
	if n.Val == 9 {
		panic("nine")
	}
}

func check(n *Node, name string) {
	if n.Next != nil && n.Next.Val == 9 {
		panic(name)
	}
}

func set(n *Node, v int) { n.Val = v }

// Later writes the node after the defer.
func Later(k int) int {
	n := &Node{Val: 9}
	defer n.check()
	n.Val = k % 12
	return n.Val
}

// Call writes it in another function, in a nested block.
func Call(k int, b bool) int {
	n := &Node{}
	if b {
		defer n.check()
	}
	set(n, k%12)
	return 1
}

// Next writes the node after it.
func Next(k int) int {
	n := &Node{Next: &Node{Val: 9}}
	defer check(n, "next")
	n.Next.Val = k % 12
	if k%5 == 0 {
		n.Next = nil
	}
	return 1
}

// Rebind gives the variable another node: the call has the first one.
func Rebind(k int) int {
	n := &Node{Val: 1}
	first := n
	defer n.check()
	n = &Node{Val: 9}
	first.Val = k % 12
	return n.Val
}
