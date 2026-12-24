// Package depnotrans does not translate: a function changes names.
package depnotrans

import ()

var names = map[int]string{0: "red"}

//lean:trusted
func Set() { names[0] = "x" }

type E struct {
	I int
	T []string
}

func (e E) Error() string { return e.T[e.I] }
