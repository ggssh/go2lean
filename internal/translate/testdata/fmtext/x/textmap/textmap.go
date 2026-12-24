// Package textmap is of another module than its user.
package textmap

type M struct{ m map[int]string }

var g = M{map[int]string{1: "a"}}

func (m M) Error() string { return m.m[1] }

func Get() error { return g }

func Set() { g.m[1] = "b" }
