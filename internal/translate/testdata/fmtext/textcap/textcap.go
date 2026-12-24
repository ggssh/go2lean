// Package textcap: the text of the error comes from a capacity.
package textcap

import (
	"fmt"

	x "example.org/x/textcap"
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
