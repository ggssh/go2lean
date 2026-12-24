// Package trustmade has a //lean:trusted function that writes a parameter and
// returns an error, in a program with an error type with memory in it (issue
// #912).
package trustmade

import (
	"crypto/rand"

	"example.com/fmtcross/depmade"
)

//lean:trusted
func Fill(b []byte) error { _, err := rand.Read(b); return err }

func IsE(e *depmade.E) bool { return e == nil }
