// Package errstatic prints an error of another package that holds a type of
// this one with a field of a third package, whose String writes a variable and
// which is in no interface (issue #887).
package errstatic

import (
	"fmt"

	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depstatic"
)

type H struct{ F depstatic.A }

func (H) Foo() int { return 1 }

//lean:trusted
func New() error {
	e, m := depinsideptr.Hidden()
	m[0] = H{}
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
