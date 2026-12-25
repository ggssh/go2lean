// Package lastvar writes an error variable of the standard library, which a new
// error can have inside (issue #1046).
package lastvar

import (
	"fmt"
	"path/filepath"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

//lean:trusted
func set() { filepath.ErrBadPattern = Bad{1} }

//lean:requires N == 0
//lean:ensures N == 0
func Glob() {
	set()
	_, err := filepath.Glob("[")
	fmt.Println(err)
}
