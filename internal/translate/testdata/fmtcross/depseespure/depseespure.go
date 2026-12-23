// Package depseespure is depsees with a pure String, and an error type.
package depseespure

import "fmt"

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { return "a" }

type E struct{ N int }

func (E) Error() string { return "e" }

//lean:ensures true
func ShowErr(err error) { fmt.Println(err) }
