package main

import "example.org/flags/lib"

// Go panics: flag redefined: n.
//
//lean:may_panic
func main() { lib.Register(); lib.Register() }
