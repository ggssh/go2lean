// mylib is a module that myapp replaces, whose path has no dot: its types
// are of another module, not of the standard library (issue #658).
package uselib

import (
	"fmt"

	"mylib"
)

//lean:ensures true
func ShowV() string { return fmt.Sprint(lib.V) }
