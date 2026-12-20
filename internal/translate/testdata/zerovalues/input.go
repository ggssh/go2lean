// Package arrays338 is the reproducer of issue #388: make([][2]byte, 1) gave
// an inner slice with no elements in the model, and a proof that the false
// contract of Zero holds was accepted.
package arrays338

// Zero is false by contract: Go returns true.
//
//lean:ensures !result
func Zero() bool {
	b := make([][2]byte, 1)
	return len(b[0][:]) == 2
}

// Right is the true contract of the same function.
//
//lean:ensures result
func Right() bool {
	b := make([][2]byte, 1)
	return len(b[0][:]) == 2
}

type Rec struct {
	A [2]byte
	N int
}

type Pair [2]byte

// The zero value of a fixed array has its elements, in make, make with a
// capacity, a named element type, a struct field and a missing map key.
func Zeros(n int, m map[int][2]byte, r map[string]Rec) int {
	a := make([][2]byte, n)
	b := make([]Pair, n, n+1)
	c := make([]Rec, n)
	x, ok := m[1]
	if ok {
		return -1
	}
	var z Rec
	return len(a[0]) + len(b[0]) + len(c[0].A) + len(m[2]) + len(x) + len(r["k"].A) + len(z.A)
}
