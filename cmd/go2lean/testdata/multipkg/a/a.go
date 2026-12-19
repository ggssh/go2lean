// Package a has a type that go2lean leaves out of its model, and a
// function that it translates.
package a

// Conn has a channel, which go2lean does not translate. No contract of the
// package uses Conn, so go2lean leaves it and its methods out of the model.
type Conn struct {
	done chan struct{}
	n    int
}

// N gives the count of c.
func (c Conn) N() int { return c.n }

// Inc adds one to x.
//
//lean:requires x < 1000
//lean:ensures  result == x + 1
func Inc(x int) int { return x + 1 }
