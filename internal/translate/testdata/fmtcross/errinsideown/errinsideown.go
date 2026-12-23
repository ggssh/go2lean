// Package errinsideown puts a type of its own inside an error of depinsidemap,
// and that error inside an error of its own (issue #870).
package errinsideown

import (
	"fmt"

	"example.com/fmtcross/depinsidemap"
)

var N int

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { N++; return "a" }

type P struct{ err error }

func (p P) Error() string { return p.err.Error() }

//lean:trusted
func NewP() P {
	e, m := depinsidemap.Hidden()
	m[1] = A{}
	return P{e}
}

//lean:ensures true
func Run() { fmt.Println(NewP()) }
