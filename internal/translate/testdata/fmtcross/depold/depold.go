// Package depold is a package that has a
// function with a name that go2lean uses, so go2lean cannot
// type-check it (issue #816).
package depold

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

// Go compiles it; go2lean has a function of this name.
func lean_old() int { return 1 }
