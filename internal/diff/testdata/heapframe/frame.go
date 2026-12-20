package heapframe

//lean:heap
type Node struct {
	Value int
	Next  *Node
}

var top, saved *Node
var depth int

func Push(v int) {
	top = &Node{Value: v, Next: top}
	depth++
}

// Save keeps an alias to the old top across subsequent allocations.
func Save() { saved = top }

func Change(v int) {
	if saved != nil {
		saved.Value = v
	}
}

func Pop() int {
	if top == nil {
		return -1
	}
	v := top.Value
	top = top.Next
	depth--
	return v
}

func Depth() int { return depth }

// Alias checks that an allocation preserves an existing alias and that a
// subsequent write through the alias is visible through the new top.
func Alias(a, b, c int) bool {
	Push(a)
	Save()
	Push(b)
	if saved == top || saved.Value != a || top.Next != saved {
		return false
	}
	Change(c)
	return Pop() == b && Pop() == c
}
