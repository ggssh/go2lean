package recursionname

// placeholderOn has the name of the library function that the model of a
// recursive call uses, and calls itself.
//
//lean:decreases n
func placeholderOn(s string, n int) string {
	if n <= 0 {
		return s
	}
	return placeholderOn(s+"x", n-1)
}

// Use calls it, next to a recursion of its own, with parameters that have
// names that the model uses.
//
//lean:decreases rec_lt
func Use(rec_lt, a, bound int) string {
	if rec_lt <= 0 {
		return placeholderOn("a", bound)
	}
	return Use(rec_lt-1, a, bound)
}
