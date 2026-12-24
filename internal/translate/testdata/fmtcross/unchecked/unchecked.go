// Package unchecked: the Error of another package divides by zero.
package unchecked

import (
	"example.com/fmtcross/uncheckederr"
)

//lean:trusted
func mk() error { return uncheckederr.E{} }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
