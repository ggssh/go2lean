// Package deferloopheap has a defer in a loop that writes the heap. The
// invariant says nothing about the deferred calls: what they do depends on the
// heap at the return.
package deferloopheap

// Node is a node of a list.
//
//lean:heap
type Node struct {
	Val  int
	Next *Node
}

func add(n *Node, x int) {
	if n != nil {
		n.Val += x
	}
}

func All(n *Node, xs []int) int {
	for _, x := range xs {
		defer add(n, x)
	}
	return len(xs)
}
