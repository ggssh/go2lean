// Package unexp prints values of unexported types of another package (issue
// #843). Pure and Hid are not in the errors.
package unexp

import (
	"fmt"

	"example.com/fmtcross/depunexp"
)

//lean:ensures result == 0
func Run() int {
	before := depunexp.Count()
	fmt.Println(depunexp.Field())
	fmt.Println(depunexp.Str())
	fmt.Println(depunexp.Ptr())
	return depunexp.Count() - before
}

//lean:ensures true
func OK() {
	fmt.Println(depunexp.Pure())
	fmt.Println(depunexp.Hid())
}
