// Package returnappendok returns append((*p)[i:], v) for a slice *p that the
// caller gets back (claim #987), and reads both slices after the call.
package returnappendok

type Graph struct{ next [][]int }

// Cycle has the shape of a depth-first search for a cycle: the literal is a
// function of its own, with the address of stack.
func (g *Graph) Cycle() []int {
	state := make([]int, len(g.next))
	left := len(g.next) // the nodes with no state
	var stack []int
	var visit func(int) []int
	//lean:decreases left
	visit = func(n int) []int {
		left--
		state[n] = 1
		stack = append(stack, n)
		//lean:invariant true
		for _, c := range g.next[n] {
			switch state[c] {
			case 1:
				//lean:invariant true
				for i, m := range stack {
					if m == c {
						return append(stack[i:], c)
					}
				}
			case 0:
				if cycle := visit(c); cycle != nil {
					return cycle
				}
			}
		}
		stack = stack[:len(stack)-1]
		state[n] = 2
		return nil
	}
	//lean:invariant true
	for n := range g.next {
		if state[n] == 0 {
			if cycle := visit(n); cycle != nil {
				return cycle
			}
		}
	}
	return nil
}

func Loop() []int {
	return (&Graph{next: [][]int{{1}, {2, 3}, {1}, {}}}).Cycle()
}

func NoLoop() []int {
	return (&Graph{next: [][]int{{1}, {2, 3}, {}, {}}}).Cycle()
}

func pop(s *[]int) { *s = (*s)[:len(*s)-1] }

func Pop() []int {
	s := []int{1, 2, 3}
	pop(&s)
	return s
}

func rest(s *[]int, v int) []int {
	*s = append(*s, v)
	return append((*s)[1:], v+1)
}

func spare() []int {
	s := make([]int, 0, 10)
	s = append(s, 1, 2)
	return s
}

func Both() int {
	s := spare()
	r := rest(&s, 3)
	return r[len(r)-1]*10 + s[len(s)-1]
}

func Later() int {
	s := spare()
	r := rest(&s, 3)
	n := r[len(r)-1]
	s = append(s, 7)
	return n*10 + s[len(s)-1]
}

func Same() int {
	s := spare()
	s = rest(&s, 3)
	s = append(s, 7)
	return s[len(s)-1]
}
