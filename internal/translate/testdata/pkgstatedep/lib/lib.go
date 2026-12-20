package lib

var n int

// Inc changes a package-level variable of lib.
func Inc() int {
	n++
	return n
}

// Count reads it.
func Count() int { return n }

// Twice has no state.
func Twice(x int) int { return 2 * x }
