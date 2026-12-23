// Package depshowfield prints a value of an interface. No type that it sees
// implements the interface (issue #853).
package depshowfield

import (
	"fmt"

	"example.com/fmtcross/depkey"
)

var N int

type A struct{}

func (A) Loud() depkey.Key { return 1 }

func (A) String() string { N++; return "a" }

type IField interface{ Field() int }

//lean:ensures true
func Show(v IField) { fmt.Println(v) }

func Count() int { return N }
