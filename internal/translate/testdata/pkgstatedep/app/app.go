package app

import "example.com/pkgstatedep/lib"

// Pure uses a function of lib that has no state: fine.
//
//lean:ensures result == 2*x
func Pure(x int) int {
	return lib.Twice(x)
}

// Next calls a function that changes a variable of lib. The state of lib is
// not a part of the state of app, so this is an error.
//
//lean:ensures true
func Next() int {
	return lib.Inc()
}

// Read reads it: an error too.
//
//lean:ensures true
func Read() int {
	return lib.Count()
}
