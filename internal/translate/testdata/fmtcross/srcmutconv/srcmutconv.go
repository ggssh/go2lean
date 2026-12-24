// Package srcmutconv changes an error of the standard library (issue #930).
package srcmutconv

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

type My struct {
	Op   string
	Path string
	Err  error
}

//lean:trusted
func mut(err error) { (*My)(err.(*fs.PathError)).Err = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func Run() int {
	_, err := os.Stat("/nope")
	mut(err)
	fmt.Println(err)
	return N
}
