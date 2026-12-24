// Package srcbroken calls the Error of a type of a package that does not
// translate, so no contract shows that it does not panic (issue #930).
package srcbroken

import (
	"example.com/fmtcross/depnotrans"
)

var N int

//lean:trusted
//lean:ensures result != nil
func mk() error { return depnotrans.E{} }

//lean:ensures true
func Run() int {
	err := mk()
	_ = err.Error()
	return N
}
