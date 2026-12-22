// Package errors has the name of a package of the standard library, and
// methods with the names of its functions (issue #841).
package errors

import stderrors "errors"

type E struct{ N int }

func (e E) Error() string { return "e" }

type T struct{ K int }

//lean:ensures result == false
func (t T) As(err error, v *E) bool { return false }

//lean:ensures result == false
func (t T) Is(err, target error) bool { return false }

//lean:ensures (result == nil) == (err == nil)
func (t T) Unwrap(err error) error { return err }

//lean:ensures (result == nil) == (a == nil)
func (t T) Join(a, b error) error { return a }

// As is a function with the name of errors.As.
//
//lean:ensures result == (n == 3)
func As(err error, n int) bool { return n == 3 }

//lean:ensures result == 0
func AsIf() int {
	var t T
	var err error = E{N: 7}
	var v E
	if t.As(err, &v) {
		return 1
	}
	return v.N
}

//lean:ensures result == false
func AsValue() bool {
	var t T
	var v E
	ok := t.As(E{N: 7}, &v)
	return ok
}

//lean:ensures result == false
func IsNil() bool {
	var t T
	return t.Is(nil, nil)
}

//lean:ensures result == false
func UnwrapNil() bool {
	var t T
	return t.Unwrap(E{N: 7}) == nil
}

//lean:ensures result == true
func JoinNil() bool {
	var t T
	return t.Join(nil, E{N: 7}) == nil
}

// StdAs calls the function of the standard library.
//
//lean:ensures result == 7
func StdAs() int {
	var v E
	if stderrors.As(E{N: 7}, &v) {
		return v.N
	}
	return 0
}
