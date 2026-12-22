// Package depbool is a package that
// declares the name bool, so go2lean cannot
// type-check it (issue #816).
package depbool

import "example.com/fmtcross/depfield"

type B struct{}

func (B) Foo() int { return 1 }

type I interface{ Foo() int }

func New() I {
	type L struct {
		B
		V depfield.A
	}
	return L{}
}

type bool = int
