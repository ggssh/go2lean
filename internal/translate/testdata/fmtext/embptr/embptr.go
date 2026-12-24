// Package embptr: the Error of an embedded pointer, which is nil, panics.
package embptr

import (
	x "example.org/x/embptr"
)

//lean:trusted
func mk() error { return x.Get() }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
