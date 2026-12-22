// Package recursion has functions that call themselves, for go2lean issue
// #797. The //lean:decreases line of the doc comment is the termination
// measure: it gets smaller at each recursive call.
package recursion

// Gcd returns the greatest common divisor of a and b (Euclid's algorithm).
//
//lean:requires a >= 0 && b >= 0
//lean:ensures  result >= 0 && ((result == 0) == (a == 0 && b == 0))
//lean:decreases b
func Gcd(a, b int) int {
	if b == 0 {
		return a
	}
	return Gcd(b, a%b)
}

// Sum returns 1 + 2 + … + n.
//
//lean:requires 0 <= n && n <= 1000000
//lean:ensures  2*result == n*(n+1)
//lean:decreases n
func Sum(n int) int {
	if n == 0 {
		return 0
	}
	return n + Sum(n-1)
}

// IsEven reports whether n is even. It and IsOdd call each other. The bound
// keeps the stack small: Go stops with a fatal error for a very large n, and
// the model has no such limit.
//
//lean:requires n <= 1000000
//lean:ensures result == (n%2 == 0)
//lean:decreases n
func IsEven(n uint) bool {
	if n == 0 {
		return true
	}
	return IsOdd(n - 1)
}

// IsOdd reports whether n is odd.
//
//lean:requires n <= 1000000
//lean:ensures result == (n%2 == 1)
//lean:decreases n
func IsOdd(n uint) bool {
	if n == 0 {
		return false
	}
	return IsEven(n - 1)
}

// Search returns an index i with a[i] == x in a[lo:hi], or -1.
//
//lean:requires 0 <= lo && lo <= hi && hi <= len(a)
//lean:ensures  result == -1 || (lo <= result && result < hi && a[result] == x)
//lean:decreases hi - lo
func Search(a []int, x, lo, hi int) int {
	if lo == hi {
		return -1
	}
	mid := lo + (hi-lo)/2
	if a[mid] == x {
		return mid
	}
	if a[mid] < x {
		return Search(a, x, mid+1, hi)
	}
	return Search(a, x, lo, mid)
}

// Fill sets the elements of a from i to v: a recursive function that
// writes a slice.
//
//lean:requires 0 <= i && i <= len(a)
//lean:ensures  len(a) == len(old(a))
//lean:ensures  forall k int :: i <= k && k < len(a) ==> a[k] == v
//lean:ensures  forall k int :: 0 <= k && k < i ==> a[k] == old(a)[k]
//lean:decreases len(a) - i
func Fill(a []int, i, v int) {
	if i == len(a) {
		return
	}
	a[i] = v
	Fill(a, i+1, v)
}

// Node is a node of a list.
type Node struct {
	Val  int
	Next *Node
}

// Last returns the value of the last node, or 0 for an empty list.
//
//lean:decreases length(n)
func (n *Node) Last() int {
	if n == nil {
		return 0
	}
	if n.Next == nil {
		return n.Val
	}
	return n.Next.Last()
}

// Depth calls itself in a loop: the measure is of the call, not of the loop.
//
//lean:requires 0 <= n && n <= 1000
//lean:ensures  0 <= result && result <= n
//lean:decreases n
func Depth(n int) int {
	if n <= 0 {
		return 0
	}
	best := 0
	//lean:invariant 0 <= best && best <= n
	for i := range 2 {
		if d := Depth((n-i)/2) + 1; d > best {
			best = d
		}
	}
	return best
}

// Collatz passes a parameter that it changed: the measure of the call is of
// the value of steps at the call.
//
//lean:requires steps >= 0
//lean:decreases steps
func Collatz(n uint, steps int) uint {
	if steps == 0 || n <= 1 {
		return n
	}
	steps--
	if n%2 == 0 {
		return Collatz(n/2, steps)
	}
	return Collatz(3*n+1, steps)
}
