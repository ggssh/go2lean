package recursiondispatch

type I interface{ V() int }
type A struct{ x int }
type B struct{ y int }

func (a A) V() int { return a.x }
func (b B) V() int { return b.y * 2 }

// F and G call each other, and call a method of an interface: the dispatcher
// of the method comes before the two.
//
//lean:decreases 2 * n
func F(i I, n int) int {
	if n <= 0 {
		return i.V()
	}
	return G(i, n) + 1
}

//lean:decreases 2*n - 1
func G(i I, n int) int { return F(i, n-1) + i.V() + late(n) }

//lean:ensures true
func Use(a, n int) int { return F(A{a}, min(n, 5)) + F(B{a}, min(n, 3)) }

type L struct{ n int }

// Error is not the method of an error type.
//
//lean:decreases n
func (l L) Error(n int) int {
	if n <= 0 {
		return l.n
	}
	return l.Error(n - 1)
}

// Last is not in a cycle with L.Last, so its full name resolves.
//
//lean:decreases n
func Last(n int) int {
	if n <= 0 {
		return 7
	}
	return Last(n - 1)
}

//lean:ensures true
func (l L) Last(n int) int { return Last(n) }

// late is after F and G, and only G, the second one, uses it: its model comes
// before the two.
func late(n int) int { return n }
