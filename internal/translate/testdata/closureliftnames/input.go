package closureliftnames

// The names in the contract of a literal are the names of the code around the
// literal, also where the package has the same name. The contracts here are
// true in Go.
const lim = 3

const k = 3

func n(x int) int { return x }

// The contract names the local lim, which the literal does not use.
//
//lean:ensures result == 4
func Local(a int) int {
	n := 0
	lim := 4
	//lean:requires lim == 4
	//lean:ensures n == lim
	f := func() { n = 4 }
	if lim == 4 {
		f()
	}
	return n
}

// The contract names a parameter of the function around the literal.
//
//lean:requires 0 <= k && k < 10
//lean:ensures result == k + 1
func Param(a, k int) int {
	n := k
	//lean:requires n == k && 0 <= k && k < 10
	//lean:ensures n == k + 1
	f := func() { n++ }
	f()
	return n
}

// The code changes the variable of the contract: it goes by its address.
//
//lean:ensures result == 2
func Changed(a int) int {
	n := 0
	lim := 1
	//lean:ensures n == lim && lim == old(lim)
	f := func() { n = lim }
	f()
	lim++
	f()
	return n
}

// A contract of a loop in the literal, and local constants.
//
//lean:ensures true
func Loop[K any](a int, x K) int {
	const lim = 5
	n := 0
	most := 5
	_ = most
	//lean:requires most == lim
	//lean:ensures n == lim && lim == 5
	f := func() {
		n = 0
		//lean:invariant 0 <= n && n <= most && most == lim
		//lean:decreases most - n
		for n < 5 {
			n++
		}
	}
	f()
	return n
}

// The variable of a quantifier is not the variable i of the function. After
// the quantifier, i is that of the function again.
//
//lean:ensures result == 1
func Bound(a int) int {
	n := 0
	i := 7
	//lean:requires (forall i, j int :: 0 <= i && i < j && j < 3 ==> i < 2) && i == 7
	//lean:ensures n == 1 && i == 8 && old(i) == 7 && exists i :: i == 9
	f := func() { n = 1; i++ }
	f()
	return n
}
