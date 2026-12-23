// Package depquiet prints errors. It has a type whose String writes a
// variable, and that is not an error, also inside a type that only it sees.
package depquiet

import "fmt"

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type I interface{ Foo() int }

type B struct{}

func (B) Foo() int { return 1 }

// Local gives an I, not an error, with a String that writes the variable.
//
//lean:trusted
func Local() I {
	type L struct {
		B
		V A
	}
	return L{}
}

//lean:ensures true
func ShowErr(err error) { fmt.Println(err) }
