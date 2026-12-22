// Package errors uses errors.As as a function value: the variable is not a
// call of errors.As by name, and has no model (issue #841).
package errors

import "errors"

type E struct{ N int }

func (e E) Error() string { return "e" }

func F(err error) bool {
	var v E
	f := errors.As
	return f(err, &v)
}
