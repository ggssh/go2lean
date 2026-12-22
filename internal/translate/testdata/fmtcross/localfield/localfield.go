// Package localfield prints values of interface types whose dynamic types are
// local to functions of another package, with a field whose String method
// writes a variable (issue #816). Hid and Pure are not in the errors.
package localfield

import (
	"fmt"

	"example.com/fmtcross/depfield"
)

//lean:ensures result == 0
func Run() int {
	before := depfield.Count()
	fmt.Println(depfield.One())
	fmt.Println(depfield.Deep())
	fmt.Println(depfield.Ptr())
	fmt.Println(depfield.Slice())
	fmt.Println(depfield.Map())
	fmt.Println(depfield.Arr())
	fmt.Println(depfield.Addr())
	fmt.Println(depfield.PtrS())
	fmt.Println(depfield.Pair())
	return depfield.Count() - before
}

//lean:ensures true
func OK() {
	fmt.Println(depfield.Hid())
	fmt.Println(depfield.Pure())
}
