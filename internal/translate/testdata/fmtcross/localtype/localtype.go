// A value of an interface type whose dynamic type is local to a function of
// another package, and whose String method writes a variable (issue #809).
package localtype

import (
	"fmt"

	"example.com/fmtcross/dep"
)

//lean:ensures result == 0
func Run() int {
	before := dep.Count()
	fmt.Println(dep.New())
	return dep.Count() - before
}
