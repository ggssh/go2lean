package main

import "bytes"

// UnreadByte without Grow: the model is exact.
func Check() int {
	var b bytes.Buffer
	b.WriteString("ab")
	b.ReadByte()
	b.UnreadByte()
	return b.Len()
}
