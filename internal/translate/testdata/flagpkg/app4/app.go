package main

import (
	"flag"

	"example.org/flags/libinit"
)

// libinit registers "n" in its init function, and so does main: Go panics.
//
//lean:may_panic
func main() {
	var x int
	flag.IntVar(&x, "n", 0, "")
	_ = libinit.Id(1)
}
