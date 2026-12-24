// Package recvassign: Error reads through its receiver after an assignment to it, so it can panic.
package recvassign

import (
	x "example.org/x/recvassign"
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
