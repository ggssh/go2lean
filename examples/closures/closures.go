// Package closures has function literals that change the variables around
// them, for go2lean issue #928. go2lean gives a literal that the function only
// calls a model of its own, and the literal can have a contract.
package closures

// Late reads a variable that the function changes after it makes the literal:
// the literal sees the new value.
//
//lean:requires n > 0 && n < 100
//lean:ensures result == n+1
func Late(n int) int {
	t := n
	//lean:ensures result == t
	get := func() int { return t }
	t++
	return get()
}

// Score adds with a literal that changes total.
//
//lean:requires 0 <= a && a <= 100 && 0 <= b && b <= 100
//lean:ensures result == a+2*b
func Score(a, b int) int {
	total := 0
	//lean:requires 0 <= x && x <= 200 && 0 <= total && total <= 1000
	//lean:ensures total == old(total) + x
	add := func(x int) { total += x }
	add(a)
	add(2 * b)
	return total
}

// Down counts the calls of a recursive literal.
//
//lean:requires n >= 0 && n <= 10
//lean:ensures result == n
func Down(n int) int {
	calls := 0
	var visit func(int)
	//lean:requires k >= 0 && k <= 10 && calls >= 0 && calls <= 20-k
	//lean:ensures calls == old(calls) + k
	//lean:decreases k
	visit = func(k int) {
		if k == 0 {
			return
		}
		calls++
		visit(k - 1)
	}
	visit(n)
	return calls
}

// Graph has the next node of each node, by name.
type Graph[N any] struct {
	Nodes map[string]N
	Next  map[string]string
}

// Walk marks at most n nodes from start, with a recursive literal that adds to
// a map of the function. A literal in a method of a generic type has the type
// parameters of the type.
//
//lean:requires d != nil && n >= 0 && n <= 100
//lean:ensures result != nil
func (d *Graph[N]) Walk(start string, n int) map[string]bool {
	seen := make(map[string]bool)
	var visit func(string, int)
	//lean:requires d != nil && k >= 0 && k <= 100 && seen != nil && len(seen) <= 1000-k
	//lean:ensures seen != nil && len(seen) <= old(len(seen))+k
	//lean:decreases k
	visit = func(name string, k int) {
		if k == 0 || seen[name] {
			return
		}
		seen[name] = true
		visit(d.Next[name], k-1)
	}
	visit(start, n)
	return seen
}
