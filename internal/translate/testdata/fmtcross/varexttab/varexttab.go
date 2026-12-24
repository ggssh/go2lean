// Package varexttab: another package writes the table that Error reads.
package varexttab

import (
	"fmt"
)

var Tab = []string{"a"}

type E[T any] struct{ v T }

func (e E[T]) Error() string { return Tab[0] }

//lean:trusted
func mk() error { return E[int]{1} }

//lean:ensures result == 1
func Run() int {
	_ = fmt.Sprint(mk())
	return 1
}
