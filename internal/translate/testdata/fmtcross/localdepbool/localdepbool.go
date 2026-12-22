// Package localdepbool prints a value of a type that is local to a function of
// a package that go2lean cannot type-check (issue #816).
package localdepbool

import (
	"fmt"

	"example.com/fmtcross/depfield"
	"example.com/fmtcross/viadepbool"
)

//lean:ensures result == 0
func Run() int {
	before := depfield.Count()
	fmt.Println(viadepbool.New())
	return depfield.Count() - before
}
