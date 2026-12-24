// Package closureliftint declares int again: a constant of the type int of Go
// has no text in it.
package closureliftint

type int int8

//lean:ensures result == 0
func F(a uint8) uint8 {
	const c = len("abcde")
	var s uint8
	//lean:ensures s == 1
	f := func() {
		y := c
		y *= 100
		if y < 0 {
			s = 1
		}
	}
	f()
	return s
}
