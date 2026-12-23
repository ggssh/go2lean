// Package ptrarg gives depptr a type argument with a String on the pointer only
// (issue #869). Nothing here is trusted.
package ptrarg

import (
	"fmt"

	"example.com/fmtcross/depptr"
)

var N int

type A struct{ X int }

func (*A) String() string { N++; return "a" }

type F struct{ X int }

func (*F) Format(fmt.State, rune) { N++ }

// P has a pure String: it is accepted.
type P struct{ X int }

func (*P) String() string { return "p" }

//lean:ensures true
func Run() {
	depptr.Show(A{X: 1})
	depptr.ShowBox(F{X: 1})
	depptr.Show(P{X: 1})
}
