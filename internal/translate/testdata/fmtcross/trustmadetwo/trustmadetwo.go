// Package trustmadetwo is as trustmade, with the package that makes the error
// two imports away (issue #912).
package trustmadetwo

import (
	"crypto/rand"

	"example.com/fmtcross/depmadetwo"
)

//lean:trusted
func Fill(b []byte) error { _, err := rand.Read(b); return err }

//lean:trusted
func Has(p []string) bool { return depmadetwo.Has(p) }
