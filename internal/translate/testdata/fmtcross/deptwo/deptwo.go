// Package deptwo has a type with two interface fields.
package deptwo

type B struct{}

func (B) Foo() int { return 1 }

type W struct {
	B
	Z interface{ Zed() }
	E interface{ Get() int }
}
