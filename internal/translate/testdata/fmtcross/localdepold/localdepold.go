// Package localdepold prints a value of a type that is local to a function of
// a package that go2lean cannot type-check (issue #816).
package localdepold

import (
	"fmt"

	"example.com/fmtcross/depfield"
	"example.com/fmtcross/viadepold"
)

//lean:ensures result == 0
func Run() int {
	before := depfield.Count()
	fmt.Println(viadepold.New())
	return depfield.Count() - before
}

// Text calls Error of an error that can be of that package (issue #859).
//
//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }
