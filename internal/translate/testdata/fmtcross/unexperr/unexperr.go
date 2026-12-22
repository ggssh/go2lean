// Package unexperr prints an error of an unexported type of another package,
// with no trusted function (issue #843).
package unexperr

import (
	"fmt"

	"example.com/fmtcross/depunexperr"
)

//lean:ensures result == 0
func Run() int {
	before := depunexperr.Count()
	fmt.Println(depunexperr.Parse("abcd"))
	return depunexperr.Count() - before
}

//lean:ensures true
func Any() { fmt.Println(depunexperr.Any()) }

//lean:ensures true
func Wrap() error { return fmt.Errorf("x: %w", depunexperr.Parse("abcd")) }
