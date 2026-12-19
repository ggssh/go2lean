// Package shapes uses an interface, type switches and type assertions, for
// go2lean issue #6.
package shapes

// Shape has an area. In the model it is one of the struct types of this
// package that implement it, or nil.
type Shape interface {
	Area() int
}

// Rect is a rectangle.
type Rect struct{ W, H int }

// Area of a rectangle.
//
//lean:requires r.W >= 0 && r.W <= 1<<30 && r.H >= 0 && r.H <= 1<<30
//lean:ensures  result == r.W*r.H
func (r Rect) Area() int { return r.W * r.H }

// Square is a square.
type Square struct{ S int }

// Area of a square.
//
//lean:requires s.S >= 0 && s.S <= 1<<30
//lean:ensures  result == s.S*s.S
func (s Square) Area() int { return s.S * s.S }

// Kind gives 1 for a rectangle, 2 for a square and 0 for nil.
//
//lean:ensures 0 <= result && result <= 2
//lean:ensures (s == nil) == (result == 0)
func Kind(s Shape) int {
	switch s.(type) {
	case Rect:
		return 1
	case Square:
		return 2
	}
	return 0
}

// SideOf gives the side of a square, and false for other shapes.
//
//lean:ensures !ok ==> side == 0
//lean:ensures s == nil ==> !ok
func SideOf(s Shape) (side int, ok bool) {
	sq, ok := s.(Square)
	if !ok {
		return 0, false
	}
	return sq.S, true
}

// UnitArea calls Area through the interface.
//
//lean:ensures result == 1
func UnitArea() int {
	var s Shape = Square{S: 1}
	return s.Area()
}
