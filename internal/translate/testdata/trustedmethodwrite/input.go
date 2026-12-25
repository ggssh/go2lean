// Package trustedmethodwrite has a //lean:trusted function that gives a value
// in an interface to the library, which calls a method of it that writes the
// memory of the value. Each function is before the one that it calls, so
// go2lean sees the write only when it looks again at the callers (#1019).
package trustedmethodwrite

import "fmt"

type T struct{ s []int }

func (t T) String() string { k(t.s); return "" }

func k(s []int) { s[0] = 1 }

//lean:trusted
func F(x any) string { return fmt.Sprint(x) }

//lean:trusted
func F2(s []int) string { return F(T{s}) }

func H(s []int) string { return F2(s) }
