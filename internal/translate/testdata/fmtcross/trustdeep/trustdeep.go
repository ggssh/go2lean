// Package trustdeep reads the state that a call changes in the trusted body of
// a second package (issue #891).
package trustdeep

import (
	"example.com/fmtcross/deptrust"
	"example.com/fmtcross/trustonly"
)

//lean:ensures result == 0
func Run() int {
	n := deptrust.Get()
	trustonly.Hook()
	return deptrust.Get() - n
}
