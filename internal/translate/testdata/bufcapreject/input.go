package main

import "bytes"

// Check is the reproducer of issue #482: Go returns false.
func Check() bool {
	var a, b bytes.Buffer
	b.Grow(1024)
	a.WriteString("ab")
	b.WriteString("ab")
	a.ReadByte()
	b.ReadByte()
	a.Grow(128)
	b.Grow(128)
	a.UnreadByte()
	b.UnreadByte()
	return a.Len() == b.Len()
}
