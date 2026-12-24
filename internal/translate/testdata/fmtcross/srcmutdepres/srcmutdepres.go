// Package srcmutdepres prints an error of the standard library that other code
// changes (issue #930).
package srcmutdepres

import (
	"fmt"
	"io/fs"

	"example.com/fmtcross/depmutdepres"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

//lean:trusted
func mut(err error) { err.(*fs.PathError).Err = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	err := depmutdepres.Open()
	mut(err)
	fmt.Println(err)
	return N
}
