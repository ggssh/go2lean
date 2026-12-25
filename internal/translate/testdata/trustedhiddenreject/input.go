// Package trustedhiddenreject has //lean:trusted functions that give a function
// value that reads an input: a function value of the model cannot (issue #988). It
// also has a case nil in the translated code.
package trustedhiddenreject

import "math/rand"

//lean:trusted
func Mk() func([]int) bool { return func(s []int) bool { return s == nil } }

//lean:trusted
func Rand() func() int { return func() int { return rand.Int() } }

type box struct{ f func([]int) bool }

//lean:trusted
func Box() box { return box{f: func(s []int) bool { return cap(s) == 0 }} }

// Pure reads no input, so it is fine.
//
//lean:trusted
func Pure() func([]int) bool { return func(s []int) bool { return len(s) == 0 } }

//lean:ensures true
func Same() bool { f := Mk(); return f(nil) == f([]int{}) }

//lean:ensures true
func Use() bool { b := Box(); return b.f(nil) && Pure()(nil) && Rand()() > 0 }

//lean:ensures true
func Nil(s []int) bool {
	switch s {
	case nil:
		return true
	}
	return false
}

// Fill gives it through a slice.
//
//lean:trusted
//lean:ensures true
func Fill(b []func([]int) bool) { b[0] = func(s []int) bool { return s == nil } }
