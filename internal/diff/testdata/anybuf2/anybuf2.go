// Package anybuf2 returns a struct with a field of the standard library.
package anybuf2

import "bytes"

type W struct {
	b bytes.Buffer
	n int
}

func Mk(n int) W { return W{n: n} }

func H(n int) int { return n + 1 }
