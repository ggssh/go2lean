// Package textaddr: the text of the error has an address.
package textaddr

import (
	"fmt"

	x "example.org/x/textaddr"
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
