// Package usebox has a struct with fields of a struct of package shapes,
// and a parameter of a named type of it: refute and run-diff print them
// and make them (issue #146).
package usebox

import "example.com/multipkg/shapes"

// Pair is two boxes.
type Pair struct {
	A, B shapes.Box
}

// Area is the area of the first box.
//
//lean:requires p.A.W >= 0 && p.A.W < 1000 && p.A.H >= 0 && p.A.H < 1000
//lean:ensures  result >= 0
func Area(p Pair) int { return p.A.W * p.A.H }

// Sides gives the number of sides of a kind.
//
//lean:ensures result == 4
func Sides(k shapes.Kind) int {
	if k == shapes.Square {
		return 4
	}
	return 3
}

// First is the first box.
//
//lean:ensures result.W == p.A.W
func First(p Pair) shapes.Box { return p.A }
