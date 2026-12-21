package right

import "example.com/pkgstatedep/lib"

func Read() int { return lib.Count() }

func Saved() int { return lib.Saved() }
