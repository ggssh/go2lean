// Package errstaticdeep is errstatic with a type that has a pure String for what
// its own package sees, and that holds a Z.
package errstaticdeep

import (
	"fmt"

	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depstaticpure"
)

var N int

type Z struct{}

func (Z) Zoo()           {}
func (Z) String() string { N++; return "z" }

type H struct{ F depstaticpure.B }

func (H) Foo() int { return 1 }

//lean:trusted
func New() error {
	e, m := depinsideptr.Hidden()
	m[0] = H{depstaticpure.Mk(Z{})}
	return e
}

type E struct{ err error }

func (e E) Error() string {
	if e.err == nil {
		return ""
	}
	return e.err.Error()
}

//lean:ensures true
func Run() { fmt.Println(E{New()}) }
