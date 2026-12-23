// Package errcalldropped calls Error of an error whose type is not in the model,
// as it is generic, local to a function, or has a field that an error type
// cannot have (issue #859).
package errcalldropped

var N int

type W[T any] struct{ X T }

func (W[T]) Error() string { N++; return "w" }

//lean:trusted
func New() error { return W[int]{} }

//lean:ensures result == old(N)
func Run() int {
	if e := New(); e != nil {
		_ = e.Error()
	}
	return N
}
