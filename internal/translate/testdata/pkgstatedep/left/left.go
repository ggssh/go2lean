package left

import "example.com/pkgstatedep/lib"

func Next() int { return lib.Inc() }

func Save(v int) { lib.Save(v) }
