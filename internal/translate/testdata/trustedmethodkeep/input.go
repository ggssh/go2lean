// Package trustedmethodkeep has a //lean:trusted function that gives a value
// in an interface to the library, which calls a method of it that keeps the
// memory of the value. Each function is before the one that it calls, so
// go2lean sees it only when it looks again at the callers (#1019).
package trustedmethodkeep

import "fmt"

type T struct{ s []int }

func (t T) String() string { k(t.s); return "" }

func k(s []int) { g = s }

var g []int

//lean:trusted
func F(x any) string { return fmt.Sprint(x) }

//lean:trusted
func F2(s []int) string { return F(T{s}) }

func H(s []int) string { return F2(s) }
