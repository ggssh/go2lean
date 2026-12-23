// Package nest has structs of package shapes inside structs, slices, maps
// and arrays.
package nest

import "example.com/multipkg/shapes"

// Id is the first function: the test reaches the types through Nest.
func Id(n shapes.Nest) shapes.Nest { return n }

// Mk makes a struct with structs of the same package in it.
func Mk(b shapes.Box) shapes.Nest {
	return shapes.Nest{B: b, L: []shapes.Leaf{{V: b.W}, {V: 1}}, M: map[int]shapes.Box{3: b}}
}

// Swap has a struct literal.
func Swap(b shapes.Box) shapes.Box { return shapes.Box{W: b.H, H: b.W} }
