// Package closureliftshift is alone, because one bad name in a package keeps all
// its literals.
package closureliftshift

type int int8

// The shift has the type of c: in Go it is 640, and an int8 is -128. No name in
// the literal has another type then, so only the check of the constant sees it.
//
//lean:requires a == 7
//lean:ensures result == 0
func Shift(a uint8) uint8 {
	const c = len("abcde")
	var s uint8
	//lean:requires a == 7
	//lean:ensures s == 0
	f := func() {
		if c<<a < 0 {
			s = 1
		}
	}
	f()
	return s
}
