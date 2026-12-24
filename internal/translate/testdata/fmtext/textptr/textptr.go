// Package textptr: Set changes the text of the error, which is a pointer.
package textptr

import (
	"fmt"

	x "example.org/x/textptr"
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
