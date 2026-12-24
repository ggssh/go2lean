// Package trustfillimp only has a nil pointer to its error type, but it imports
// a package that uses reflect, which can make a value of the type (issue #912).
package trustfillimp

import (
	"crypto/rand"

	"example.com/fmtcross/depreflect"
)

type E struct{ P []byte }

func (*E) Error() string { return "" }

//lean:trusted
func Kind(n int) int { return depreflect.Kind(n) }

//lean:trusted
func Mk(b []byte) error { _, err := rand.Read(b); return err }
