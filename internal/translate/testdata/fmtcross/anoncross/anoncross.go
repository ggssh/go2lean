// Package anoncross gives a struct with no name, as an error, to a package that
// prints it and that does not see that it has a Format (issue #819).
package anoncross

import "example.com/fmtcross/deperr"

//lean:trusted
func New() error {
	return struct {
		deperr.E
		deperr.F
	}{}
}

//lean:ensures result == 0
func Run() int {
	before := deperr.Count()
	deperr.Show(New())
	return deperr.Count() - before
}
