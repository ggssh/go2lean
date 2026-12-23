// Package trustwrite gives a value of its own type to an interface of another
// package, in a //lean:trusted body: the method writes the slice (issue #892).
package trustwrite

import "example.com/fmtcross/deptrust"

type X struct{ N int }

func (X) Put(s []int) { s[0] = 2 }

//lean:trusted
func Call(s []int) { deptrust.Call(X{1}, s) }

//lean:ensures true
func Run() int {
	s := []int{1}
	Call(s)
	return s[0]
}
