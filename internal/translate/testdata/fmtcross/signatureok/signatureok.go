// Package signatureok is signature with a pure String.
package signatureok

import "example.com/fmtcross/depbox"

type A struct{ X int }

func (A) String() string { return "a" }

//lean:ensures true
func Go(b depbox.Box[A]) { b.Show() }
