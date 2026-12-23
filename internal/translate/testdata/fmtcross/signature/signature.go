// Package signature has a type argument only in a signature or a type
// declaration (issue #876). Go has nothing trusted.
package signature

import "example.com/fmtcross/depbox"

var N int

type A struct{ X int }

func (A) String() string { N++; return "a" }

//lean:ensures result == old(N)
func Go(b depbox.Box[A]) int { b.Show(); return N }

//lean:trusted
func Mk() (b depbox.Box[A]) { return }

//lean:ensures result == old(N)
func Run() int { Mk().Show(); return N }

type S struct{ B depbox.Box[A] }

//lean:ensures true
func Field(s S) { s.B.Show() }
