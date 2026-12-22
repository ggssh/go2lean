// Package recursionstate has a recursion whose measure does not get smaller in
// a package with state, reached through a function that Lean computes once.
package recursionstate

var count int

//lean:decreases n
func at(n int) int {
	if n >= 5 {
		return 1
	}
	return at(n + 1)
}

func once() int { return at(2) }

// Plain does not use the state.
func Plain(n int) int { return once() + n }

// Adds uses it. No result shows the state: the model starts again from the
// first state after it stops, and Go does not.
func Adds(n int) int {
	count += n
	return once()
}
