// Package textptr is of another module than its user.
package textptr

type M struct{ s string }

var g = &M{"a"}

func (m *M) Error() string { return m.s }

func Get() error { return g }

func Set() { g.s = "b" }
