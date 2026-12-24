// Package textinner is of another module than its user.
package textinner

import "fmt"

var tab = map[string]int{"a": 1, "b": 2, "c": 3}

type K int

func (K) String() string {
	s := ""
	for k := range tab {
		s += k
	}
	return s
}

type M struct{ n K }

func (m M) Error() string { return fmt.Sprint(m.n) }

func Get() error { return M{1} }

func Set() {}
