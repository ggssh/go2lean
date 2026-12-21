// The reproducer of issue #658: myapp/a is a package of the module, though
// its path has no dot, so the String and GoString of its types are checked.
package run

import (
	"fmt"

	"myapp/a"
)

//lean:ensures result == 0
func Run() int { t := &a.T{}; fmt.Println(t); return t.X }

//lean:ensures true
func Go(g a.G) string { return fmt.Sprintf("%#v", g) }
