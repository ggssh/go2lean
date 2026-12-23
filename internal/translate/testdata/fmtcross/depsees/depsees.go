// Package depsees prints errors. It sees A, which has an effect, and it does not
// see depinsidemap.
package depsees

import "fmt"

var N int

type A struct{}

func (A) Foo() int       { return 1 }
func (A) String() string { N++; return "a" }

//lean:ensures true
func ShowErr(err error) { fmt.Println(err) }
