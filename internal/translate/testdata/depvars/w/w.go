// Package w writes lib.Mode.
package w

import "example.com/depvars/lib"

func init() { lib.Mode = 2; lib.ErrW = nil }
