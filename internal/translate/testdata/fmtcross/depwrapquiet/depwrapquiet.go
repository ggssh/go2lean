// Package depwrapquiet gives an error of a type that only it sees, with a pure
// Error, and with fields of package depquiet whose String is not pure.
package depwrapquiet

import "example.com/fmtcross/depquiet"

type quiet struct{}

func (quiet) Error() string { return "quiet" }

//lean:trusted
//go:noinline
func New() error {
	// box has no methods, so no value of it is in the error.
	type box struct{ W depquiet.I }
	type wrap struct {
		quiet
		V depquiet.A
		W depquiet.I
	}
	return wrap{W: box{W: depquiet.Local()}.W}
}
