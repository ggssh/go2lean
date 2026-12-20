package main

import "bytes"

// Grow in a function literal cannot read an input: rejected (issue #482).
func Check() int {
	var b bytes.Buffer
	f := func() { b.Grow(1024) }
	f()
	return b.Len()
}
