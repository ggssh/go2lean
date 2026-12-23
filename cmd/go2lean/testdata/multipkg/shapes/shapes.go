// Package shapes has the types that package usebox uses in its structs
// and parameters (issue #146).
package shapes

// Box is a box.
type Box struct {
	W, H int
}

// Kind is a kind of shape.
type Kind int

// Square is a kind.
const Square Kind = 2

// Leaf is a struct that only a slice of Nest has.
type Leaf struct{ V int }

// Nest has the other types, and inside a slice, a map and an array.
type Nest struct {
	B Box
	L []Leaf
	M map[int]Box
	A [2]Kind
}
