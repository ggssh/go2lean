// Package textaddr is of another module than its user.
package textaddr

import "fmt"

type M struct{ n int }

func (m M) Error() string { return fmt.Sprint(new(int)) }

func Get() error { return M{1} }

func Set() {}
