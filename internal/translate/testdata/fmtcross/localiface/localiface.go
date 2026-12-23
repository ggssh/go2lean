// Package localiface prints a value whose type is local to a function of
// another package and holds an error of this package: the String method of the
// type calls Error of it, which is not pure (issues #731, #809).
package localiface

import (
	"fmt"

	"example.com/fmtcross/deplocaliface"
)

var N int

type E struct{ Msg string }

func (e E) Error() string { N++; return e.Msg }

//lean:ensures true
func Run() { fmt.Println(deplocaliface.New(E{Msg: "x"})) }
