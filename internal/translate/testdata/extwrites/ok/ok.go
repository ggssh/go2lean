// Package ok uses a function of package a that reads only variables that
// no other package writes: it translates.
package ok

import "example.com/extwrites/a"

// Hi greets.
//
//lean:ensures result == "a!"
func Hi() string { return a.Hello() + "!" }
