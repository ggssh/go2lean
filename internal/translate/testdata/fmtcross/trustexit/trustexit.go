// Package trustexit declares no error type, but it imports a package that makes
// an exec.ExitError with memory in it (issue #912).
package trustexit

import (
	"crypto/rand"

	"example.com/fmtcross/depexit"
)

//lean:trusted
func Fill(b []byte) error { _, err := rand.Read(b); return err }

//lean:trusted
func Has(b []byte) bool { return depexit.New(b) }
