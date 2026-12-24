// Package srcvarerr prints a value whose String reads an error that changes
// (issue #930).
package srcvarerr

import (
	"fmt"
)

type PE struct{ S string }

func (e *PE) Error() string { return e.S }

var p = &PE{"r"}

var tab error = p

type T struct{}

func (T) String() string { return tab.Error() }

//lean:trusted
func set() { p.S = "x" }

//lean:ensures result == 0
func Run() int {
	s := fmt.Sprint(T{})
	set()
	if s != fmt.Sprint(T{}) {
		return 1
	}
	return 0
}
