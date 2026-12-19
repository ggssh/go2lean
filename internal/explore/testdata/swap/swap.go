// Package swap has an assignment of two variables at once: Go computes the
// two values first, and then assigns them.
package swap

// Run swaps x and y. It panics if they are not swapped.
//
//lean:system
func Run() {
	ch := make(chan int, 1)
	x, y := 1, 2
	x, y = y, x
	if x != 2 || y != 1 {
		panic("not swapped")
	}
	ch <- x
}
