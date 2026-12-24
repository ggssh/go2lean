// Package recvcall: Error calls a method on a pointer that can be nil.
package recvcall

import (
	x "example.org/x/recvcall"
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
