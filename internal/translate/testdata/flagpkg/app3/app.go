package main

import (
	"flag"

	"example.org/flags/lib"
)

// main registers "n" itself, and so does lib: Go panics.
//
//lean:may_panic
func main() {
	var x int
	flag.IntVar(&x, "n", 0, "")
	lib.Register()
}
