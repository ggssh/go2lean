// Package paniccmp: Error compares two values that can hold a slice.
package paniccmp

type E[T comparable] struct{ v T }

func (e E[T]) Error() string {
	if e.v == e.v {
		return "a"
	}
	return "b"
}

//lean:trusted
func mk() error { return E[any]{v: []int{}} }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
