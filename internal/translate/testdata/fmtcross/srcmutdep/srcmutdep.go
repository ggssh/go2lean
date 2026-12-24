// Package srcmutdep prints an error of the standard library that other code
// changes (issue #930).
package srcmutdep

import (
	"fmt"
	"os"

	"example.com/fmtcross/depmutdep"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

//lean:trusted
func mut(err error) { depmutdep.Mut(err, Bad{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	_, err := os.Stat("/nope")
	mut(err)
	fmt.Println(err)
	return N
}
