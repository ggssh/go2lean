// Package errhidden puts a type of its own in a map that an unexported field of an
// error of depinsidemap holds (issue #870).
package errhidden

import (
	"fmt"

	"example.com/fmtcross/depinsidemap"
)

var N int

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { N++; return "a" }

//lean:trusted
func New() error {
	e, m := depinsidemap.Hidden()
	m[1] = A{}
	return e
}

//lean:ensures true
func Run() { fmt.Println(New()) }
