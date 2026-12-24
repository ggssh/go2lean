// Package textrange is of another module than its user.
package textrange

var tab = map[string]int{"a": 1, "b": 2, "c": 3}

type M struct{ n int }

func keys() string {
	s := ""
	for k := range tab {
		s += k
	}
	return s
}

func (m M) Error() string { return keys() }

func Get() error { return M{1} }

func Set() {}
