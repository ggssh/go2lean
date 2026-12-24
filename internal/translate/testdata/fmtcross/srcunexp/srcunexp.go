// Package srcunexp gives an error of a type that it does not see to package
// deppanic, which calls its Error (issue #930).
package srcunexp

import (
	"example.com/fmtcross/deppanic"
	"example.com/fmtcross/depunseen"
)

var N int

func f(e error) { _ = deppanic.TextPGive(e) }

//lean:trusted
//lean:ensures result != nil
func mk() error { return depunseen.New() }

//lean:ensures true
func Run() int {
	err := mk()
	f(err)
	return N
}
