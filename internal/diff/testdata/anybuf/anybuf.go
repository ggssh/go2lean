// Package anybuf has a struct with a field of the standard library, and any.
package anybuf

import "bytes"

type W struct {
	B bytes.Buffer
	N int
}

func (w *W) Put(s string) { w.B.WriteString(s) }

func G(n int) any { return n }

func H(n int) int { return n + 1 }
