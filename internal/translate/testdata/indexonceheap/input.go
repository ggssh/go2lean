// Package indexonceheap has two places with one text, where the method in the
// index writes only a node of the heap (issue #1025).
package indexonceheap

//lean:heap
type counter struct{ n int }

func (c *counter) next() int { c.n++; return c.n - 1 }

// Append reads the element 1 and writes the element 0.
func Append() int {
	c := &counter{}
	s := [][]int{{3, 1}, {2}}
	s[c.next()] = append(s[c.next()], 5)
	return len(s[0])
}
