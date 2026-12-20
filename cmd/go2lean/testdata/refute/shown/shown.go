// Package shown has the inputs and results that go2lean refute prints: a
// struct with a String method, a float argument, a struct with a nil pointer
// field (issue #146).
package shown

// Pair has a String method, which fmt runs and the model does not.
type Pair struct{ A, B int }

func (p Pair) String() string { return "pair" }

//lean:ensures result.A == 0
func Make(a int) Pair { return Pair{a, 1} }

// Node is owned by its parent: the pointer is an Option in the model.
type Node struct {
	V    int
	Next *Node
}

//lean:ensures result == 0
func Sum(n Node) int {
	if n.Next == nil {
		return n.V
	}
	return n.V + n.Next.V
}

//lean:ensures result == 0
func Neg(x float64) int {
	if x < 0 {
		return 1
	}
	return 0
}

// Issue #149: a bounded quantifier in a contract is decidable.
//
//lean:ensures result ==> (exists i int :: 0 <= i && i < len(xs) && xs[i] > 0)
func Positive(xs []int) bool { return len(xs) > 0 }

//lean:ensures result == (forall i int :: 0 <= i && i < len(xs) ==> xs[i] > 0)
func AllPositive(xs []int) bool { return len(xs) > 0 }
