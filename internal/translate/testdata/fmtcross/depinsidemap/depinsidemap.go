// Package depinsidemap is depinside with an error type that only it sees, and
// that holds the interface in an unexported field.
package depinsidemap

import "fmt"

type I interface{ Foo() int }

type hidden struct{ m map[int]I }

func (x hidden) Error() string { return fmt.Sprint(x.m) }

// Hidden also gives the map that the error holds.
//
//lean:trusted
//go:noinline
func Hidden() (error, map[int]I) {
	m := map[int]I{}
	return hidden{m}, m
}
