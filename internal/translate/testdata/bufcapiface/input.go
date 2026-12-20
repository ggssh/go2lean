package main

import "bytes"

type grower interface{ Grow(n int) }

type unreader interface{ UnreadByte() error }

type holder struct{ buf bytes.Buffer }

func grow(g grower) { g.Grow(1024) }

func back(u unreader) bool { return u.UnreadByte() == nil }

// Grow and UnreadByte are in different functions, through interfaces and a field.
func Check() bool {
	var h holder
	grow(&h.buf)
	h.buf.WriteString("ab")
	h.buf.ReadByte()
	return back(&h.buf)
}
