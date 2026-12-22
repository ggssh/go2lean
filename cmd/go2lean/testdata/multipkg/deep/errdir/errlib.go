// Package errlib is in the nested directory deep/errdir, and its name is
// not the name of the directory: the identity of its sentinel comes from
// its import path, in its model and in the model of usesent (issue #146).
package errlib

import "errors"

// ErrDeep is a sentinel error.
var ErrDeep = errors.New("errlib: deep")

// Check gives ErrDeep for a negative number.
//
//lean:ensures (n < 0) == (result == ErrDeep)
func Check(n int) error {
	if n < 0 {
		return ErrDeep
	}
	return nil
}
