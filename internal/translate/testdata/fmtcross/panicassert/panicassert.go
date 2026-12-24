// Package panicassert: Error has a type assertion.
package panicassert

type E[T any] struct{ v T }

func (e E[T]) Error() string {
	return any(e.v).(string)
}

//lean:trusted
func mk() error { return E[int]{1} }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
