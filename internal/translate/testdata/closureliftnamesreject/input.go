package closureliftnamesreject

func f(x int) int { return 5 }

// It is not clear if result is the variable or the result of the literal.
//
//lean:ensures true
func Result(a int) int {
	result := 5
	n := 0
	//lean:ensures result == 5
	g := func(x int) int { n = x; return 7 }
	return result + g(1) + n
}

//lean:ensures true
func Results(a int) int {
	result1 := 5
	n := 0
	//lean:ensures result1 == 5
	g := func(x int) (int, int) { n = x; return 7, 8 }
	x, y := g(1)
	return result1 + n + x + y
}

// The contract of the loop names the literal, and the package has an f too.
//
//lean:ensures true
func Literal(a int) int {
	n := 0
	f := func(x int) int { n = x; return 7 }
	i := 0
	//lean:invariant 0 <= i && i <= 3 && f(1) == 5
	//lean:decreases 3 - i
	for i < 3 {
		i++
	}
	return n + f(1)
}

// The same in the contract of another literal.
//
//lean:ensures true
func Other(a int) int {
	n := 0
	f := func(x int) int { n = x; return 7 }
	//lean:ensures f(1) == 5
	g := func() { n = 5 }
	g()
	return n + f(1)
}

type T int8

// A type of the function.
//
//lean:ensures true
func Type(a int) int {
	type T int
	n := 0
	//lean:ensures T(300) == 300
	g := func() { n = 5 }
	g()
	return n + int(T(0))
}

// A constant with a type that has no text outside.
//
//lean:ensures true
func Const(a int) int {
	const c = 1.5
	n := 0
	//lean:ensures c > 1
	g := func() { n = 5 }
	g()
	return n
}

// A type parameter that the lifted function does not have.
//
//lean:ensures true
func Param[K ~int8 | ~int16](a int, k K) int {
	n := 0
	//lean:ensures K(1) == 1
	g := func() { n = 5 }
	g()
	return n
}

// Another lim hides the variable of the contract at the call.
//
//lean:ensures true
func Hidden(a int) int {
	lim, n := 4, 0
	//lean:ensures n == lim
	g := func() { n = 4 }
	for lim := 0; lim < 3; lim++ {
		g()
	}
	return n + lim
}
