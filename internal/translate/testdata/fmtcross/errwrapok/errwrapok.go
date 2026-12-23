// Package errwrapok has errors that print the error that they wrap, next to a
// package that has such an error too: it is accepted, as each call goes to an
// error inside the one before (issue #878).
package errwrapok

import (
	"fmt"

	"example.com/fmtcross/depwraperr"
)

type E struct{ err error }

func (e E) Error() string {
	if e.err == nil {
		return ""
	}
	return fmt.Sprint(e.err)
}

type F struct{ err error }

func (e F) Error() string {
	if e.err == nil {
		return ""
	}
	return fmt.Sprintf("x: %v", e.err)
}

//lean:ensures true
func Run() {
	_ = depwraperr.Num()
	fmt.Println(E{})
	fmt.Println(F{})
}
