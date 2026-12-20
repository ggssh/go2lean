package main

import (
	"example.org/flags/liba"
	"example.org/flags/libb"
)

// Each package registers "n" once, and Go panics: flag redefined: n.
//
//lean:may_panic
func main() { liba.Register(); libb.Register() }
