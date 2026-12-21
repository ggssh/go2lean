// What still translates in a module whose path has no dot: a call of a
// function of another package of the module, a pure String of the package
// and a type of the standard library.
package ok

import (
	"fmt"
	"strings"

	"myapp/a"
)

type P struct{ X int }

func (p P) String() string { return "p" }

//lean:ensures result == 4
func Four() int { return a.Twice(2) }

//lean:ensures true
func Show(p P, s string) { fmt.Println(p, strings.ToUpper(s)) }
