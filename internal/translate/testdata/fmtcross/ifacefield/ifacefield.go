// Package ifacefield prints values of types of package depholder, which it does
// not import, with a value of package depfill in an interface field (issue
// #853). Pure is not in the errors.
package ifacefield

import (
	"fmt"

	"example.com/fmtcross/depfill"
)

//lean:ensures result == 0
func Run() int {
	before := depfill.Count()
	fmt.Println(depfill.Field())
	return depfill.Count() - before
}

//lean:ensures true
func OK() { fmt.Println(depfill.Pure()) }
