package main

import "bytes"

// Grow without UnreadByte or UnreadRune does not depend on the capacity.
func Check() int {
	var b bytes.Buffer
	b.Grow(1024)
	b.WriteString("ab")
	b.ReadByte()
	b.Grow(128)
	return b.Len()
}
