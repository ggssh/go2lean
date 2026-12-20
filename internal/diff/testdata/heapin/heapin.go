// Package heapin has functions with pointers to //lean:heap types as
// parameters: a list, a tree and a counter. run-diff and go2lean refute make
// the heap that they start from (issue #327): nil pointers, two arguments
// that are one node (an alias), and nodes that two others point to (a shared
// tail, a shared subtree).
package heapin

// Node is a node of a list of integers.
//
//lean:heap
type Node struct {
	Val  int
	Tag  string
	Next *Node
}

// Tree is a node of a binary tree.
//
//lean:heap
type Tree struct {
	Key         int
	Left, Right *Tree
}

// Counter counts, and keeps its history.
//
//lean:heap
type Counter struct {
	N    int
	Name string
	Hist []int
}

// Reg holds an owned slice of pointers to nodes. The test makes its nodes:
// nil elements, a node twice in the slice (identity), and a node that is also
// the tail of another.
//
//lean:heap
type Reg struct {
	Items []*Node
}

// Fixed holds two pointers in an array, which the test cannot make: its
// functions are skipped, with the reason.
//
//lean:heap
type Fixed struct {
	Pair [2]*Node
}

// Peek tells if the first pointer of the array is nil.
func Peek(f *Fixed) bool {
	return f.Pair[0] == nil
}

// Count is the number of items of a register.
func Count(r *Reg) int {
	return len(r.Items)
}

// First gives the first item of a register, or nil.
func First(r *Reg) *Node {
	if len(r.Items) == 0 {
		return nil
	}
	return r.Items[0]
}

// Twice tells if the first two items are one node. The contract is false when
// they are: the identity of the nodes is kept in the slice.
//
//lean:requires r != nil
//lean:ensures !result
func Twice(r *Reg) bool {
	return len(r.Items) >= 2 && r.Items[0] == r.Items[1]
}

// Total adds the values of the items that are not nil. A node that the slice
// holds twice is added twice.
func Total(r *Reg) int {
	s := 0
	for _, n := range r.Items {
		if n != nil {
			s += n.Val
		}
	}
	return s
}

// SetItems sets the value of each item. A node that the slice holds twice, or
// that is the tail of another item, is written through each name.
func SetItems(r *Reg, v int) {
	for _, n := range r.Items {
		if n != nil {
			n.Val = v
		}
	}
}

// Add puts a node after the items of a register.
func Add(r *Reg, n *Node) {
	r.Items = append(r.Items, n)
}

// Bump adds one to the counter and keeps the old value in its history. The
// contract is false for a counter at the largest int: N wraps.
//
//lean:requires c != nil
//lean:ensures c.N == old(c.N)+1
func Bump(c *Counter) {
	c.Hist = append(c.Hist, c.N)
	c.N++
}

// Get reads the counter: a nil counter panics.
func Get(c *Counter) int {
	return c.N
}

// Add2 adds 1 to a and 10 to b. The contract is false when a and b are the
// same counter.
//
//lean:requires a != nil && b != nil && a.N < 1000 && b.N < 1000 && a.N > -1000 && b.N > -1000
//lean:ensures a.N == old(a.N)+1 && b.N == old(b.N)+10
func Add2(a, b *Counter) {
	a.N += 1
	b.N += 10
}

// Swap swaps the values of two counters.
func Swap(a, b *Counter) {
	t := a.N
	a.N = b.N
	b.N = t
}

// Same tells if two pointers are one counter.
func Same(a, b *Counter) bool {
	return a == b
}

// IsNil tells if the counter is nil.
func IsNil(c *Counter) bool {
	return c == nil
}

// Cons makes a list node in front of a list.
//
//lean:ensures result != nil && result.Val == v && result.Next == p
func Cons(p *Node, v int) *Node {
	return &Node{Val: v, Next: p}
}

// Sum adds the values of a list.
func Sum(p *Node) int {
	s := 0
	//lean:decreases length(q)
	for q := p; q != nil; q = q.Next {
		s += q.Val
	}
	return s
}

// Len is the length of a list.
func Len(p *Node) int {
	n := 0
	//lean:decreases length(q)
	for q := p; q != nil; q = q.Next {
		n++
	}
	return n
}

// SetAll sets the value of each node of a list. Two lists that share a tail
// both change in the tail.
func SetAll(p *Node, v int) {
	//lean:decreases length(q)
	for q := p; q != nil; q = q.Next {
		q.Val = v
	}
}

// Last gives the last node of a list, or nil.
func Last(p *Node) *Node {
	if p == nil {
		return nil
	}
	q := p
	//lean:decreases length(q)
	for q.Next != nil {
		q = q.Next
	}
	return q
}

// Append puts the list b after the last node of the list a, and gives a.
// (When a and b are the same list, the result is a cycle: only the code
// makes it.)
func Append(a, b *Node) *Node {
	if a == nil {
		return b
	}
	Last(a).Next = b
	return a
}

// Mirror swaps the children of a tree. The contract is false when the two
// children are the same node: a shared subtree.
//
//lean:requires t != nil
//lean:ensures t.Left == old(t.Right) && t.Right == old(t.Left) && t.Left != t.Right
func Mirror(t *Tree) {
	l := t.Left
	t.Left = t.Right
	t.Right = l
}

// Top adds the keys of a tree and its two children.
func Top(t *Tree) int {
	if t == nil {
		return 0
	}
	s := t.Key
	if t.Left != nil {
		s += t.Left.Key
	}
	if t.Right != nil {
		s += t.Right.Key
	}
	return s
}

// Grow makes the left child of a tree, if it has none, and gives it.
func Grow(t *Tree, k int) *Tree {
	if t.Left == nil {
		t.Left = &Tree{Key: k}
	}
	return t.Left
}
