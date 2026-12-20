package heapzerook

// Unit has size zero, and is not on the heap.
type Unit struct{}

// Node has a field of size zero and a field that is not: its size is not
// zero, so two allocations have two addresses (issue #450).
//
//lean:heap
type Node struct {
	N    int
	U    Unit
	Tail [0]int
}

var a, b *Node

//lean:ensures result
func Fresh() bool {
	a = &Node{}
	b = &Node{}
	return a != b
}

// Same uses a value of size zero, with no address.
func Same(x, y Unit) bool {
	return x == y
}
