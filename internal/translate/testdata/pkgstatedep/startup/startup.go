package startup

import (
	_ "example.com/pkgstatedep/hook"
	"example.com/pkgstatedep/lib"
)

//lean:ensures true
func Read() int { return lib.Count() }
