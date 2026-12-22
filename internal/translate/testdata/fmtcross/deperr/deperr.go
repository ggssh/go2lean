// Package deperr prints an error. No type of it is an error that has a Format
// with an effect (issue #819).
package deperr

import "fmt"

var N int

type E struct{}

func (E) Error() string { return "e" }

type F struct{}

func (F) Format(s fmt.State, v rune) { N++ }

//lean:ensures true
func Show(err error) { fmt.Println(err) }

func Count() int { return N }
