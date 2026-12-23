// Package errstaticelem is errstatic with a slice, not a field.
package errstaticelem

import (
	"fmt"

	"example.com/fmtcross/depinsideptr"
	"example.com/fmtcross/depstatic"
)

type H []depstatic.A

func (H) Foo() int { return 1 }

//lean:trusted
func New() error {
	e, m := depinsideptr.Hidden()
	m[0] = H{depstatic.A{}}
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
