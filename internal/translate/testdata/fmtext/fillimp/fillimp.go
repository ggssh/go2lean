// Package fillimp only has a nil pointer to its error type, but it imports a
// package of another module, which can make a value of the type (issue #912).
package fillimp

import (
	"crypto/rand"

	x "example.org/x/fillimp"
)

type E struct{ P []byte }

func (*E) Error() string { return "" }

//lean:trusted
func Kind(n int) int { return x.Kind(n) }

//lean:trusted
func Mk(b []byte) error { _, err := rand.Read(b); return err }
