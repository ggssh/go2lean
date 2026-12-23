// Package generrfmt has an Error method that prints an error of an unexported
// type of another package.
package generrfmt

import (
	"fmt"

	"example.com/fmtcross/depgenerr"
)

type P struct{ err error }

func (p P) Error() string { return fmt.Sprintf("%v", p.err) }

//lean:ensures result == 0
func Run() int {
	before := depgenerr.Count()
	fmt.Println(P{err: depgenerr.New()})
	return depgenerr.Count() - before
}
