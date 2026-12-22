package recursion

// Fact calls itself in an expression.
//
//lean:requires n >= 0
//lean:decreases n
func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}

// Ping and Pong call each other, with two measures.
//
//lean:decreases 2 * n
func Ping(n uint8) int {
	if n == 0 {
		return 0
	}
	return Pong(n-1) + 1
}

//lean:decreases 2*n + 1
func Pong(n uint8) int {
	return Ping(n)
}

type acc struct{ total int }

// Add writes through its receiver, passes a ... parameter and changes a
// parameter before the call.
//
//lean:decreases n
func (a *acc) Add(n int, more ...int) {
	if n <= 0 {
		return
	}
	a.total += len(more)
	n--
	a.Add(n, n, n)
}

// Lit calls itself in a function literal, twice in one expression, and in the
// argument of its own call.
//
//lean:decreases n
func Lit(n int) int {
	if n <= 0 {
		return 0
	}
	f := func(k int) int { return Lit(k-1) + Lit(k-2) }
	return f(n) + Lit(Lit(n-1)-1)
}

// Use calls a recursive function from outside of its cycle: a plain call.
func Use(n int) int { return Fact(3) + n }
