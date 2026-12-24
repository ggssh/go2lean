// Package textok: nothing can change the text of the error, so it is accepted.
package textok

import (
	"fmt"

	x "example.org/x/textok"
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
