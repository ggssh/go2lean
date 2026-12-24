// Package textemb is of another module than its user.
package textemb

type I struct{ s string }

var g = &I{"a"}

func (i I) Error() string { return i.s }

func G() *I { return g }

func Set() { g.s = "b" }
