// Package textinner: as textrange, in a value that the Error method prints.
package textinner

import (
	"fmt"

	x "example.org/x/textinner"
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
