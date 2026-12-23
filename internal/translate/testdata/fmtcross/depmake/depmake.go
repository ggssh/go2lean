// Package depmake gives a value of a type that only it sees (issue #822).
package depmake

import "example.com/fmtcross/depshow"

type I interface{ Foo() int }

type B struct{}

func (B) Foo() int { return 1 }

//lean:trusted
func Local() I {
	type L struct {
		B
		V depshow.A
	}
	return L{}
}
