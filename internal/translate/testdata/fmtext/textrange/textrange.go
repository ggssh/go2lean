// Package textrange: the text of the error has the keys of a map in a random order.
package textrange

import (
	"fmt"

	x "example.org/x/textrange"
)

//lean:trusted
func mk() error { return x.Get() }

//lean:trusted
func set() { x.Set() }

//lean:ensures result == true
func Run() bool {
	a := mk()
	s := fmt.Sprint(a)
	set()
	return s == fmt.Sprint(a)
}
