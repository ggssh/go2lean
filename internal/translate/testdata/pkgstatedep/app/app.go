package app

import (
	"time"

	"example.com/pkgstatedep/left"
	"example.com/pkgstatedep/lib"
	"example.com/pkgstatedep/right"
)

var local int

// Pure calls a function of lib that has no state.
//
//lean:ensures result == 2*x
func Pure(x int) int {
	return lib.Twice(x)
}

func next() int { return left.Next() }

// BumpAndRead changes local and imported state, then reads the imported
// variable through a second import path.
//
//lean:ensures true
func BumpAndRead() int {
	local++
	next()
	return right.Read()
}

// Both calls must run against the same state, even with nested arguments.
//
//lean:ensures true
func AddNext() int {
	return lib.Add(next())
}

// RoundTrip allocates in lib and reads through a second import path.
//
//lean:ensures true
func RoundTrip(v int) int {
	left.Save(v)
	return right.Saved()
}

// Ticks uses the caller's world on both sides of a call that uses a heap.
//
//lean:ensures true
func Ticks() {
	_ = time.Now()
	_ = lib.Tick()
	_ = time.Now()
}

//lean:may_panic
func Fail() { lib.Fail() }
