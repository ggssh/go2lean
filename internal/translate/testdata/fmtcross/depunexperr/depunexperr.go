// Package depunexperr gives an error of an unexported type. The function is
// too big to inline, so export data does not have the type (issue #843).
package depunexperr

import (
	"fmt"
	"strings"
)

var N int

type w struct{ X int }

func (w) Error() string { return "w" }

func (w) Format(fmt.State, rune) { N++ }

//lean:requires len(s) < 1000
//lean:ensures true
func Parse(s string) error {
	if strings.ToUpper(s) == strings.ToLower(s) {
		return nil
	}
	return w{X: len(s)}
}

//lean:trusted
//go:noinline
func Any() any { return w{} }

func Count() int { return N }
