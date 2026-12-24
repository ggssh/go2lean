// Package varshared: the table that Error reads has the memory of os.Args.
package varshared

import (
	"fmt"
	"os"
)

var tab = os.Args

type E[T any] struct{ v T }

func (e E[T]) Error() string { return tab[0] }

//lean:trusted
func mk() error { return E[int]{1} }

//lean:trusted
func set() { os.Args[0] = "b" }

//lean:ensures result == true
func Run() bool {
	err := mk()
	s := fmt.Sprint(err)
	set()
	return s == fmt.Sprint(err)
}
