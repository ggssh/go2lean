// Package embed prints values, of another package, of struct types that embed a struct with an
// unexported name: fmt calls the methods of its exported fields (issue #816).
// It does not do so for the Hid ones, which are not in the errors.
package embed

import (
	"fmt"

	"example.com/fmtcross/depembed"
)

//lean:ensures result == 0
func Run() int {
	before := depembed.Count()
	fmt.Println(depembed.Pkg())
	fmt.Println(depembed.Local())
	fmt.Println(depembed.Deep())
	fmt.Println(depembed.Any())
	fmt.Println(depembed.Nested())
	fmt.Println(depembed.Ptr())
	fmt.Println(depembed.MapKey())
	fmt.Println(depembed.Err())
	return depembed.Count() - before
}

//lean:ensures true
func OK() {
	fmt.Println(depembed.HidPtr())
	fmt.Println(depembed.HidSlice())
	fmt.Println(depembed.HidMap())
	fmt.Println(depembed.HidField())
}
