// Package app writes memory that has two names because of a function of
// another package (issue #913). Read, Separate and Ints have no error.
package app

import "github.com/kitproj/go2lean/internal/translate/testdata/sharepairspkg/lib"

func Two() int {
	s, t := lib.Two()
	s[0] = 5
	return t[0]
}

func Read() int {
	s, t := lib.Two()
	return s[0] + t[0]
}

func Separate() int {
	s, t := lib.Own()
	s[0] = 5
	return t[0]
}

type pair struct{ a, b []int }

func fields() pair {
	s, t := lib.Two()
	return pair{s, t}
}

func Fields() int {
	p := fields()
	p.a[0] = 5
	return p.b[0]
}

func Push() int {
	s := &lib.Stack[[]int]{}
	v := []int{1}
	s.Push(v)
	v[0] = 5
	return s.Items[0][0]
}

func Ints() int {
	s := &lib.Stack[int]{}
	s.Push(1)
	s.Push(2)
	s.Items[0] = 7
	return s.Items[1]
}
