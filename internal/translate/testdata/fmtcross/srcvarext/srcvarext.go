// Package srcvarext prints an error that reads a table that package
// srcvarextw writes (issue #930).
package srcvarext

import (
	"fmt"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

var Tab = []string{"r"}

type E struct{ I int }

func (e E) Error() string { return Tab[e.I] }

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	var err error = E{0}

	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}
