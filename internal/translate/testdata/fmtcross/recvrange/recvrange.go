// Package recvrange: Error ranges into its receiver, which can then be nil.
package recvrange

type E[T any] struct {
	msg string
	v   T
}

func (e *E[T]) Error() string {
	for _, e = range []*E[T]{nil} {
	}
	return e.msg
}

//lean:trusted
func mk() error { return &E[int]{} }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
