// Package textemb: a type of this package has the Error of a type of another module, through a pointer.
package textemb

import (
	"fmt"

	x "example.org/x/textemb"
)

type M struct{ *x.I }

//lean:trusted
func mk() error { return M{x.G()} }

//lean:trusted
func set() { x.Set() }

//lean:ensures result == true
func Run() bool {
	a := mk()
	s := fmt.Sprint(a)
	set()
	return s == fmt.Sprint(a)
}
