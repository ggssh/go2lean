// Package emptystructreject has uses of struct{} with no model (issue #928).
package emptystructreject

import "fmt"

func Print() string { return fmt.Sprint(struct{}{}) }

func Any() any { return struct{}{} }

func Assert(x any) bool {
	_, ok := x.(struct{})
	return ok
}

func Array() bool {
	var a, b [3]struct{}
	return a == b
}

// Blank has a field, so it is not struct{}.
func Blank() bool {
	x := struct{ _ int }{}
	_ = x
	return true
}
