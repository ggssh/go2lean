// Package tupdep prints the results of a call of another package, and a
// value of it with a trusted String method that prints such results
// (issue #808).
package tupdep

import (
	"fmt"
	"log"

	"example.com/fmtcross/tuples"
)

//lean:ensures true
func Run() { log.Println(tuples.Pair()) }

//lean:ensures true
func Trusted(w tuples.W) { fmt.Println(w) }
