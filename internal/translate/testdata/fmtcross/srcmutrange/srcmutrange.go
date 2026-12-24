// Package srcmutrange changes an error of the standard library (issue #930).
package srcmutrange

import (
	"fmt"
	"io/fs"
	"os"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

//lean:trusted
func mut(err error) {
	pe := err.(*fs.PathError)
	for _, pe.Err = range []error{Bad{1}} {
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	_, err := os.Stat("/nope")
	mut(err)
	fmt.Println(err)
	return N
}
