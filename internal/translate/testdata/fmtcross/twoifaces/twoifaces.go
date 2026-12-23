// Package twoifaces prints a value of a type with two interface fields: both
// count.
package twoifaces

import (
	"fmt"

	"example.com/fmtcross/deptwofill"
)

//lean:ensures true
func Run() { fmt.Println(deptwofill.New()) }
