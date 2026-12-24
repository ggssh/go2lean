package closurelift

// Sum adds with a function literal that changes total.
//
//lean:requires len(a) <= 1000 && forall i int :: 0 <= i && i < len(a) ==> 0 <= a[i] && a[i] <= 1000
//lean:ensures result >= 0
func Sum(a []int) int {
	total := 0
	//lean:requires x >= 0 && x <= 1000 && total >= 0 && total <= 1000000
	//lean:ensures total == old(total) + x
	add := func(x int) { total += x }
	//lean:invariant total >= 0 && total <= 1000*iterations()
	for _, x := range a {
		add(x)
	}
	return total
}

// Late uses a variable that changes after the literal is made.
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

// Fact has a recursive literal.
//
//lean:requires n >= 0 && n <= 10
//lean:ensures result == 0
func Down(n int) int {
	calls := 0
	var f func(int) int
	//lean:requires k >= 0 && k <= 10 && calls >= 0 && calls <= 20 - k
	//lean:ensures result == 0 && calls == old(calls) + k
	//lean:decreases k
	f = func(k int) int {
		if k == 0 {
			return 0
		}
		calls++
		return f(k - 1)
	}
	r := f(n)
	return r
}

type G[N any] struct {
	Nodes map[string]N
	Next  map[string]string
}

//lean:requires d != nil && n >= 0 && n <= 100
//lean:ensures result != nil
func (d *G[N]) Walk(start string, n int) map[string]bool {
	seen := make(map[string]bool)
	var visit func(string, int)
	//lean:requires d != nil && k >= 0 && k <= 100 && seen != nil
	//lean:ensures seen != nil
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

type P struct {
	X, Y int
	A    [2]int
}

func (p *P) Inc() { p.X++ }

// Fields: the literal writes fields and elements of captured values, and
// calls a method that takes the address.
func Fields(k int) int {
	const step = 2
	var p P
	set := func(d int) {
		p.Inc()
		p.Y += d * step
		p.A[1] = p.X
	}
	set(k)
	set(1)
	return p.X + p.Y + p.A[1]
}

// Nested: a literal in a literal, which changes a variable of each.
func Nested(k int) int {
	n := k
	f := func(x int) int {
		m := x
		g := func() { n += m; m++ }
		g()
		g()
		return m
	}
	a := f(1)
	return a + n
}

// Mutual: two literals that call each other.
func Mutual(k int) bool {
	n := 0
	var even, odd func(int) bool
	//lean:decreases i
	even = func(i int) bool {
		n++
		if i <= 0 {
			return true
		}
		return odd(i - 1)
	}
	//lean:decreases i
	odd = func(i int) bool {
		if i <= 0 {
			return false
		}
		return even(i - 1)
	}
	r := even(k)
	return r && n > 0
}

// InPlace calls a literal where it is made.
func InPlace(a int) int {
	n := a
	func() {
		if n > 10 {
			return
		}
		n++
	}()
	return n
}

// Named has a literal with named results and a variadic parameter.
func Named(a int) int {
	n := 0
	f := func(xs ...int) (q, r int) {
		n++
		q = len(xs)
		r = n
		return
	}
	x, y := f(a, a)
	return x + y
}

// PerPass: each pass of the loop has its own k (Go 1.22).
func PerPass(a []int) int {
	t := 0
	for i := range a {
		k := i
		add := func() { t += k; k++ }
		add()
		add()
	}
	return t
}

// Loop: the contract of a loop in the literal names a captured variable, and
// i is the variable of the loop, not the captured one.
func Loop(a []int) int {
	i, n := 0, 0
	count := func() {
		i++
		//lean:invariant i >= 0 && (n >= 0 || n < 0)
		//lean:decreases len(a) - i
		for i := 0; i < len(a); i++ {
			n++
		}
	}
	count()
	return n + i
}
