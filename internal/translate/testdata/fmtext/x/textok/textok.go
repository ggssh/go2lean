// Package textok is of another module than its user.
package textok

import (
	"fmt"
	"strconv"
)

type K int

var names = [...]string{"a", "b"}

func (k K) String() string {
	if k == 0 {
		return names[0]
	}
	return "K" + strconv.Itoa(int(k))
}

type M struct {
	k K
	s string
}

func (m M) Error() string { return fmt.Sprintf("%v: %s", m.k, m.s) }

func Get() error { return M{1, "z"} }

func Set() {}
