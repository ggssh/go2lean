// Package bodyonly prints values of types of package depin, which it does not
// import, and which only the bodies of depbody use (issue #845). Pure is not in
// the errors.
package bodyonly

import (
	"fmt"

	"example.com/fmtcross/depbody"
)

//lean:ensures true
func Run() {
	fmt.Println(depbody.Named())
	fmt.Println(depbody.Anon())
	fmt.Println(depbody.Local())
	fmt.Println(depbody.Any())
}

//lean:ensures true
func OK() { fmt.Println(depbody.Pure()) }
