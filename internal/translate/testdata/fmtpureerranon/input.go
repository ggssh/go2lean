// Package fmtpureerranon has an Error method that calls Error of an interface
// that only a struct with no name implements.
package fmtpureerranon

import "fmt"

var N int

type A struct{}

func (A) Error() string { N++; return "a" }

type B struct{}

func (B) Code() int { return 1 }

type Coded interface {
	Error() string
	Code() int
}

type E struct{ c Coded }

func (e E) Error() string { return "e: " + e.c.Error() }

//lean:trusted
func New() E {
	return E{c: struct {
		A
		B
	}{}}
}

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(New())
	return N
}
