// Package generrok is generr with a pure Error: it is accepted.
package generrok

import (
	"fmt"

	"example.com/fmtcross/deppureerr"
)

type E struct{ err error }

func (e E) Error() string {
	if e.err == nil {
		return "e"
	}
	return e.err.Error()
}

//lean:ensures true
func Print() { fmt.Println(E{err: deppureerr.New()}) }

//lean:ensures true
func Call() {
	if e := deppureerr.New(); e != nil {
		_ = e.Error()
	}
}
