// Package panicbase: Error calls strconv.FormatInt with a base that is not one.
package panicbase

import "strconv"

type E[T any] struct{ v T }

func (e E[T]) Error() string { return strconv.FormatInt(100, 37) }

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
