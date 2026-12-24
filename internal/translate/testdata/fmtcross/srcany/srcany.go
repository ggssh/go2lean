// Package srcany prints a value of package depany, which holds an error of
// this package (issue #930).
package srcany

import (
	"fmt"

	"example.com/fmtcross/depany"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	v := depany.F(Bad{1})
	fmt.Println(v)
	return N
}
