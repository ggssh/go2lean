// Package app calls functions of another package that append to a slice with
// a longer second name (issue #980). Read has no error.
package app

import "github.com/kitproj/go2lean/internal/translate/testdata/growsharepkg/lib"

func Add() int {
	p := &lib.P{A: []int{1}}
	b := p.A
	p.A = p.A[:0]
	p.Add(5)
	return b[0]
}

func Set() int {
	p := &lib.P{A: []int{1}}
	b := p.A
	p.Set(5)
	return b[0]
}

func two() ([]int, []int) {
	s := []int{1}
	return s, s[:0]
}

func Grow() int {
	x, y := two()
	p := lib.P{A: y}
	n := p.Grow()
	return x[0]*10 + n
}

func Read() int {
	p := &lib.P{A: []int{1}}
	b := p.A
	p.Add(5)
	return b[0]
}
