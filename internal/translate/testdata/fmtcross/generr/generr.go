// Package generr calls Error of an error of an unexported generic type of
// another package, in an Error method that fmt calls (issue #856) and directly
// (issue #859).
package generr

import (
	"fmt"

	"example.com/fmtcross/depgenerr"
)

type E struct{ err error }

func (e E) Error() string {
	if e.err == nil {
		return "e"
	}
	return e.err.Error()
}

//lean:ensures result == 0
func Print() int {
	before := depgenerr.Count()
	fmt.Println(E{err: depgenerr.New()})
	return depgenerr.Count() - before
}

//lean:ensures result == 0
func Call() int {
	before := depgenerr.Count()
	if e := depgenerr.New(); e != nil {
		_ = e.Error()
	}
	return depgenerr.Count() - before
}
