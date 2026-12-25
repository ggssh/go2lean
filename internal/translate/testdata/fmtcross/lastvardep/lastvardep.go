// Package lastvardep prints an error of the standard library, in a program where
// another package writes an error variable of it (issue #1046).
package lastvardep

import (
	"fmt"
	"path/filepath"

	"example.com/fmtcross/deplastvar"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

//lean:ensures true
func Glob() {
	deplastvar.Set(Bad{1})
	_, err := filepath.Glob("[")
	fmt.Println(err)
}
