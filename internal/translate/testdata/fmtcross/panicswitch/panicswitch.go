// Package panicswitch: Error compares two values that can hold a slice, in a switch.
package panicswitch

type E[T comparable] struct{ v T }

func (e E[T]) Error() string {
	switch e.v {
	case e.v:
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
