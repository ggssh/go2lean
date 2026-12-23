// Package fmttypeparamiface has interfaces whose methods have a type parameter:
// A does not implement interface{ Get() T }, but it implements the one of
// mk[int] (issue #871).
package fmttypeparamiface

import "fmt"

var N int

type I interface{ Foo() int }

type A struct{}

func (A) Get() int       { return 1 }
func (A) String() string { N++; return "a" }

type B struct{}

func (B) Foo() int { return 1 }

//lean:trusted
func New() I { return mk[int]() }

//lean:trusted
func mk[T any]() I {
	type J interface{ Get() T }
	type w struct {
		B
		G J
	}
	g, _ := any(A{}).(J)
	return w{G: g}
}

//lean:ensures true
func Run() { fmt.Println(New()) }
