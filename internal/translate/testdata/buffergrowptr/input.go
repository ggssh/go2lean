package main

import "bytes"

func reserve(b *bytes.Buffer, n int) { b.Grow(n) }

// Check grows through a pointer, in a callee and directly: each Grow takes a
// fresh tick (issue #482).
func Check() bool {
	b := &bytes.Buffer{}
	b.WriteString("ab")
	b.ReadByte()
	reserve(b, 128)
	b.Grow(64)
	err := b.UnreadByte()
	return err == nil
}
