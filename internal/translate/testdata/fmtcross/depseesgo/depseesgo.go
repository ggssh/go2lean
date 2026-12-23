// Package depseesgo is depsees with a GoString in place of a String.
package depseesgo

import "fmt"

var N int

type A struct{}

func (A) Foo() int         { return 1 }
func (A) GoString() string { N++; return "a" }

//lean:ensures true
func ShowErr(err error) { fmt.Printf("%#v", err) }
